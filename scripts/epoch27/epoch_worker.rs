// Shared transport and scan worker for both buyer implementations.
struct Worker {
    weight: Matrix,
    masks: Masks,
}
impl Worker {
    fn respond(&self, epoch: usize, q: &BsgsSubringBatchQuery) -> BsgsSubringResponse {
        let w = &self.weight;
        assert_eq!(q.k, w.k);
        assert_eq!(q.b_packed.len(), q.active_rows * w.k);
        assert!(q.row_offset + q.active_rows <= 64);
        let mask = self
            .masks
            .rows(epoch, q.row_offset, q.active_rows)
            .expect("unstaged mask slot");
        let a: Vec<_> = q
            .b_packed
            .iter()
            .map(|&x| x.rem_euclid(Q_STREAM as i64) as u64)
            .collect();
        let mut b_star = w.scan_rows::<8>(&a, Q_STREAM);
        for (dr, y) in b_star.chunks_exact_mut(w.n).enumerate() {
            for (j, v) in y.iter_mut().enumerate() {
                let m = mask[dr * w.n + j];
                *v = (*v + m) % Q_STREAM;
            }
        }
        BsgsSubringResponse {
            row_offset: q.row_offset,
            active_rows: q.active_rows,
            n_cols: w.n,
            b_star,
        }
    }
}

// Exactly two precomputed masks per projection in this experiment. The
// separate worker receives no private probes, session secrets or clear x.
// The stdin/stdout pair inherited from the model driver remains buyer-only.
fn run_worker(path: &str) {
    let mut model = File::open(path).unwrap();
    let mut input = BufReader::new(std::io::stdin().lock());
    let mut output = BufWriter::new(std::io::stdout().lock());
    let index = std::fs::read_to_string("index").unwrap();
    let mut workers = Vec::new();
    let mut resident = 0;
    for (i, line) in index.lines().enumerate() {
        let weight = Matrix::new(columns(&mut model, line));
        let masks = Window::benchmark(i, EPOCH_ROWS)
            .receive(weight.n, &mut input)
            .unwrap();
        resident += weight.bytes() + masks.bytes();
        workers.push(Worker { weight, masks });
    }
    assert_eq!(workers.len(), 256);
    assert_eq!(resident, 6_599_385_088);
    output.write_all(b"WORKER27").unwrap();
    output.flush().unwrap();
    let mut count = 0;

    loop {
        let mut h = [0; 4];
        if input.read(&mut h[..1]).unwrap() == 0 {
            break;
        }
        input.read_exact(&mut h[1..]).unwrap();
        let [i, id, off, rows] = h.map(usize::from);
        let w = &workers[i];
        assert!(id < 2 && rows > 0 && off + rows <= 64);
        let mut data = vec![0; 8 * rows * w.weight.k];
        input.read_exact(&mut data).unwrap();
        let q = BsgsSubringBatchQuery {
            layer: i as u64,
            row_offset: off,
            active_rows: rows,
            k: w.weight.k,
            b_packed: data
                .chunks_exact(8)
                .map(|b| i64::from_le_bytes(b.try_into().unwrap()))
                .collect(),
        };
        let r = w.respond(id, &q);
        count += 1;
        for v in r.b_star {
            output.write_all(&v.to_le_bytes()).unwrap();
        }
        output.flush().unwrap();
    }
    assert_eq!(count, 256 * (5 + 1) + 1);
}
use std::process::{ChildStdin, ChildStdout};
struct Remote {
    tx: BufWriter<ChildStdin>,
    rx: BufReader<ChildStdout>,
    sent: usize,
    calls: usize,
    received: usize,
}
impl Remote {
    fn respond(
        &mut self,
        epoch: usize,
        q: &BsgsSubringBatchQuery,
        n: usize,
    ) -> BsgsSubringResponse {
        let h = [q.layer as usize, epoch, q.row_offset, q.active_rows]
            .map(|v| u8::try_from(v).unwrap());
        self.tx.write_all(&h).unwrap();
        for v in &q.b_packed {
            self.tx.write_all(&v.to_le_bytes()).unwrap();
        }
        self.tx.flush().unwrap();
        self.sent += h.len() + 8 * q.b_packed.len();
        let mut bytes = vec![0; 8 * n * q.active_rows];
        self.rx.read_exact(&mut bytes).unwrap();
        self.received += bytes.len();
        self.calls += 1;
        BsgsSubringResponse {
            row_offset: q.row_offset,
            active_rows: q.active_rows,
            n_cols: n,
            b_star: bytes
                .chunks_exact(8)
                .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                .collect(),
        }
    }
}
