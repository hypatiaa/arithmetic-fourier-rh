"""Run after editing the Arithmetic Atlas. The retired viewer snapshot is frozen. The archived ArcadeDB export remains immutable."""
from pathlib import Path
import json
from urllib.parse import quote

root = Path(__file__).resolve().parent.parent

def read(file, marker):
    text = (root / file).read_text(encoding="utf8")
    return json.JSONDecoder().raw_decode(text.split(marker,1)[1])[0]

archive = read("connections/graph.js", "atlasGraph=")["vertices"]
full = read("index.html","const ATLAS=")
mini = read("archive/liu-minimal.txt","const SNAPSHOT = ")
sources = {n["id"]:n for n in full["nodes"]}
extra, routes, edges = {}, {}, set()
for prefix, data in [("f:",full),("m:",mini)]:
    ids = {prefix+n["id"] for n in data["nodes"]}
    for n in data["nodes"]:
        key = prefix+n["id"]
        if key in archive:
            continue
        src = sources.get(n["id"],{})
        ev = n.get("evidence",{})
        note = n.get("desc") or " ".join(filter(None,[ev.get("verified"),ev.get("remaining")])) or n.get("summary","")
        row = dict(title=n["label"],note=note,status=n.get("statusLabel") or n.get("status",""))
        if src.get("label")==n["label"]:
            row["source"] = src.get("url")
            row["receipt"] = src.get("replayUrl")
            row["signature"] = src.get("code") if n.get("kind")!="open" and src.get("kind")!="open" else None
        links = n.get("relatedLinks",[]) or [[x["label"],x["href"]] for x in ev.get("links",[])]
        seen = {row.get("source"),row.get("receipt")}
        row["links"] = []
        for label,url in links:
            if url not in seen and url.startswith("https://"):
                row["links"].append([label,url])
                seen.add(url)
        assert row.get("source") or row["links"], key
        extra[key] = row
    for route in data["routes"]:
        path = [prefix+s for s in route["steps"] if prefix+s in ids]
        if prefix=="m:":
            for i in path:
                if i in extra:
                    routes.setdefault(i,"#node?id="+quote(i[2:])+"&route="+quote(route["id"]))
        for u,w in zip(path,path[1:]):
            if u!=w and (u in extra or w in extra):
                edges.add((u,"Reading path",w))
    assert ids <= archive.keys() | extra.keys()
    print(prefix,len(ids),"destinations",sum(i in extra for i in ids),"supplemental")
for i in extra:
    if i.startswith("m:") and i[2:] in sources:
        edges.add(("f:"+i[2:],"Other edition",i))
payload=dict(entries=extra,routes=routes,edges=sorted(edges))
(root/"connections/current.js").write_text("const currentAtlas = "+json.dumps(payload,ensure_ascii=False,separators=(",",":"))+";\n",encoding="utf8")

