-- One receiver and one outbox for one counter. Only the listener has Bind.
interface Bind = { bind : int * str -> unit ; query log : unit -> str list }

object receiver (origin : ref Ctl, facet : int, epoch : int, box : ref Outbox) : Surface + Bind = {
  state request : (int * str) option = None
  state results : str list = []
  fun record s = results := results @ [s]
  on bind (id, expected) =
    case request of None => request := Some (id, expected) | Some _ => raise Fail "already bound"
  on log () = results
  on update text =
    case request of
      None => ()
    | Some (id, expected) =>
        if text <> expected then record "mismatch"
        else if List.exists (fn f => f.id = facet andalso f.epoch = epoch andalso f.live)
                            (ask origin.facets())
        then if ask box.effect(id, "delivered " ^ text ^ "\n") then record "deliver" else record "duplicate"
        else record "revoked"
}
