#!/bin/bash
# Praxis encrypt/decrypt of a one-block SHA-256 preimage statement at the paper's Table 4 parameters,
# using the independent Rust backend github.com/matthewdgreen/praxis-witness-encryption (pinned),
# plus the DPF-PIR scan bench. Run on a quiet Linux box: WORKDIR=<scratch> bash run_praxis.sh
set -euo pipefail
export WORKDIR=${WORKDIR:?set WORKDIR to a scratch directory}; D=$WORKDIR; mkdir -p $D; cd $D
[ -d pwe ] || git clone -q https://github.com/matthewdgreen/praxis-witness-encryption pwe
(cd pwe && git checkout -q 7962a47)
[ -d aikwua ] || git clone -q https://github.com/emberian/aikwua aikwua
(cd aikwua && git fetch -q && git checkout -q 8a662f0ab5b41320828bd0913e77195ae90727ec)
cd pwe/native
export RUSTUP_TOOLCHAIN=1.99.1
RUSTFLAGS='-C target-cpu=native' SWARM_MEM_MAX=16G swarm-build cargo build --release --locked 2>&1 | tail -3
echo '== pir scan (single thread)'
(cd $D/aikwua/probe/we/pir-scan && RUSTFLAGS='-C target-cpu=native' CARGO_TARGET_DIR=$D/pir-target SWARM_MEM_MAX=8G swarm-build cargo build --release -q 2>&1 | tail -3 && taskset -c 20 $D/pir-target/release/pir-scan)
BIN=$D/pwe/native/target/release/praxis-native
P=$D/pwe/native/parameters/paper-sizing.json
cd $D; R=$D/run1; rm -rf $R; mkdir -p $R
echo "== admissibility at our shape (independent checker)"
python3 -I - <<'PY'
import os,sys,json,types
W=os.environ['WORKDIR']
pkg=types.ModuleType('praxis'); pkg.__path__=[W+'/pwe/praxis']; sys.modules['praxis']=pkg  # skip __init__ (needs py_ecc)
from fractions import Fraction as F
from praxis.parameters import Parameters
from praxis import security as S
p=Parameters(**json.load(open(W+'/pwe/native/parameters/paper-sizing.json')))
theta=F(2**20-1,2**221)
cert=json.load(open(W+'/pwe/research/security/paper-certificate.json'))['constants']
for N,nc,fm in ((391693,1694,2047),(26525,11165,1),(1193625,502205,1)):
  print(N,'dim-ceiling ok:',S.necessary_dimension_check(N,100)['not_ruled_out_by_this_check'])
  r=S.generic_checks(N,nc,fm,p,theta); print(' ',r['checks'],'log2 E2',round(r['E2_log2_approx'],1))
  ic=S.inverse_checks(N,cert); print('  inverse I1-I6 all pass:',all(ic.values()),[k for k,v in ic.items() if not v])
PY
echo "== statement"
python3 aikwua/probe/we/sha256_bqs.py $R/sha
python3 - <<'PY'
import os; W=os.environ['WORKDIR']; w=bytearray(open(W+'/run1/sha.witness','rb').read()); w[600]^=1
open(W+'/run1/bad.witness','wb').write(w)
PY
head -c 32 /dev/urandom > $R/msg
$BIN estimate 26525 11165 1 $P || true
export PRAXIS_THREADS=8 PRAXIS_RAM_GIB=24 PRAXIS_DISK_GIB=60
echo "== encrypt"
/usr/bin/time -v $BIN encrypt $R/sha.bqs $R/msg $R/ct $P 2> $R/enc.time; tail -n +1 $R/enc.time | grep -E "Elapsed|Maximum resident|User time|System time"
ls -l $R/ct
echo "== decrypt honest"
/usr/bin/time -v $BIN decrypt $R/sha.bqs $R/sha.witness $R/ct $R/out $P 2> $R/dec.time; grep -E "Elapsed|Maximum resident|User time" $R/dec.time
cmp $R/msg $R/out && echo "ROUNDTRIP OK"
echo "== decrypt with one flipped witness bit (the engine's witness pre-check, not a security test)"
if $BIN decrypt $R/sha.bqs $R/bad.witness $R/ct $R/out2 $P 2> $R/bad.err; then echo "BAD WITNESS ACCEPTED"; else echo "bad witness refused:"; tail -2 $R/bad.err; fi
rm -f $R/ct
echo DONE
