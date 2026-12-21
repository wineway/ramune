"""Extract the protocol history consumed by formal/Audit.tla from raw events."""
from collections import defaultdict


def mask(nodes):
    return sum(1 << (node - 1) for node in set(nodes))


def extract(rows):
    empty = dict(role=0, term=0, commit=0, log=[], round=0)
    state = defaultdict(lambda: empty)
    campaigns = {}
    voters = defaultdict(dict)
    matches = defaultdict(dict)
    elections, advances, reads = [], [], []
    opened = {}
    # This extraction uses the message and disk fields independently
    # checked by Trace.tla. It never imports the C++ quorum calculation.
    for row in rows:
        node, term, step = row["id"], row["term"], row["step"]
        old = state[node]
        key = node, term
        sender, _, kind, epoch, seq, index = row["input"][:6]
        # A blocked input cannot contribute evidence. A higher real term
        # demotes the receiver before the reply is dispatched.
        if row["op"] == "M" and row["status"] == 0 and epoch == old["term"] == term:
            origin = rows[row["origin"] - 1]
            if kind == 1 and old["role"] == 1:
                voters[key][sender] = origin["media"]
            if kind == 3 and old["role"] == 2:
                log = origin["media"][:index]
                if log != old["log"][:index]:
                    raise ValueError(f"acknowledged a different prefix at step {step}")
                matches[key][sender] = max(index, matches[key].get(sender, 0))
            if kind == 6 and node in opened and seq == old["round"]:
                opened[node]["replies"] |= mask([sender])
        if row["role"] == 2 and old["role"] != 2:
            voters[key][node] = old["log"]
            vt, vi = [0] * 5, [0] * 5
            for voter, log in voters[key].items():
                vt[voter - 1] = log[-1][0] if log else 0
                vi[voter - 1] = len(log)
            elections.append(dict(term=term, time=step, log=row["log"],
                                  tail=len(old["log"]), votes=mask(voters[key]),
                                  vt=vt, vi=vi))
            campaigns[key] = len(elections)
        if row["role"] == 2 or (old["role"] == 2 and old["term"] == term and row["op"] != "X"):
            owner = campaigns[key]
            leader = elections[owner - 1]
            if row["log"][:len(leader["log"])] != leader["log"]:
                raise ValueError(f"leader modified a published log slot at step {step}")
            leader["log"] = row["log"]
            pos = row["commit"]
            if old["commit"] < pos:
                matches[key][node] = row["durable"]
                support = mask(n for n, k in matches[key].items() if k >= pos)
                advances.append(dict(owner=owner, time=step, pos=pos,
                                     cap=len(old["log"]), acks=support))
            if row["round"] and row["op"] == "R" and not old["round"]:
                q = next(i for i, a in enumerate(advances, 1)
                         if a["owner"] == owner and a["pos"] == old["commit"])
                opened[node] = dict(q=q, mark=step, high=len(old["log"]),
                                    replies=mask([node]))
        if row["success"]:
            reads.append(dict(opened[node], applied=row["applied"]))
        if not row["round"]:
            opened.pop(node, None)
        state[node] = row
    return dict(elections=elections, advances=advances, reads=reads)
