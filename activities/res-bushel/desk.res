-- The desk can propose a result. It holds neither the agent key nor the grant.
datatype answer = Waiting | ..
interface Inbox = { query read : str -> answer }
interface Desk = { review : str -> unit ; query plan : unit -> str * int }

object inbox (ticket : str, units : int) : Inbox = {
  on read key = Waiting
}

object desk (mail : ref Inbox) : Desk = {
  state proposal : str * int = ("", 0)
  on plan () = proposal
  on review key =
    let copies = 2 in
      case ask mail.read(key) of
        Waiting => proposal := (key, 0)
}
