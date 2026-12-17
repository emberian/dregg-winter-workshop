"""The press checks existing application decisions before issuing a new number."""
from . import delta, repair
from .kernel import digest, require


def book(issues):
    log = repair.Book()
    for i in range(1, len(issues) + 1):
        log.issue(issues[str(i)]["edition"])
    return log


def decide(state, command, signers):
    issues = state["apps"].setdefault("edition", {})
    number = len(issues) + 1
    require(set(command) == {"title", "text", "performance"} and state["editor"] in signers,
            "editor required")
    for field in ("title", "text"):
        require(type(command[field]) is str and 0 < len(command[field]) <= 4096, "missing copy")
    cut = state["apps"]["interview"][str(number)]
    require(cut["status"] == "released", "no joint release")
    # Delta holds an addressed parcel until the musician accepts it.
    play = command["performance"]
    score = delta.replay(play)
    r = play["result"]
    require(type(r["issue"]) is int and r["issue"] == number
            and r["editor"] == state["editor"] and r["edition"] == state["name"]
            and r["parcel"] in state["apps"]["delta"]["pending"], "missing original performance")
    page = dict(name=state["name"], issue=number, editor=state["editor"],
                title=command["title"], text=command["text"], revision=state["revision"] + 1,
                branch=r["branch"], taps=r["taps"], depth=r["depth"], score=score,
                drops=r["drops"], paid=r["fee"])
    page["edition"] = digest(["edition/v1", page])
    issues[str(number)] = page
    return {"page": page, "pin": book(issues).pin}, [], []
