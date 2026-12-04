"""Summarize and verify all scale_budget_probe statuses in evidence/scale_budget_probes.json."""

from pathlib import Path
import json


def main() -> None:
    root = Path(__file__).resolve().parent
    data = json.loads((root / "evidence" / "scale_budget_probes.json").read_text(encoding="utf-8"))
    for name, res in data["probes"].items():
        counts = res.get("counts", {})
        bad = [f"{r['id']}:{r['status']}" for r in res["rows"] if r["status"] != "holds"]
        print(f"{name}: status={res['status']} rows={len(res['rows'])} counts={counts} non_holds={bad}")


if __name__ == "__main__":
    main()
