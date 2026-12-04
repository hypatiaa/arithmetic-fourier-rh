"""Verify latest fvlt-fourier v0.15.0 tools on Neo (local MCP server) and Scout."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent
EVIDENCE = BASE / "evidence"
EVIDENCE.mkdir(parents=True, exist_ok=True)

sys.path.insert(0, str(Path(r"c:\Users\robin\s6_atom\FVLT_PUBLIC_RELEASE_v0_15_0_20261204")))
import probe as release_probe

LOCAL_MCP_SERVER = Path(
    r"c:\Users\robin\s6_atom\FVLT_HILBERT_READOUT_SKILL_20261204\tools\fvlt-fourier\mcp_server.py"
)
RELEASE_MCP_SERVER = Path(
    r"c:\Users\robin\s6_atom\FVLT_PUBLIC_RELEASE_v0_15_0_20261204\fvlt-fourier-0.15.0\mcp_server.py"
)
CACHED_SCHEMAS_DIR = Path(r"C:\Users\robin\.gemini\antigravity\mcp\fvlt-fourier")
MCP_CONFIG = Path(r"C:\Users\robin\.gemini\config\mcp_config.json")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def list_tools(cmd):
    calls = [
        ("initialize", {"protocolVersion": "2025-06-18", "clientInfo": {"name": "tool-check", "version": "1"}, "capabilities": {}}),
        ("tools/list", {}),
    ]
    wire = "".join(json.dumps(dict(jsonrpc="2.0", id=i, method=m, params=p)) + "\n" for i, (m, p) in enumerate(calls, 1))
    proc = subprocess.run(cmd, input=wire, text=True, capture_output=True, check=True, timeout=45)
    replies = [json.loads(line)["result"] for line in proc.stdout.splitlines()]
    init, cat = replies
    return init["serverInfo"], sorted(t["name"] for t in cat["tools"])


def main():
    local_probe = release_probe.check([sys.executable, "-B", str(LOCAL_MCP_SERVER)])
    local_info, local_tools = list_tools([sys.executable, "-B", str(LOCAL_MCP_SERVER)])

    mcp_cfg = json.loads(MCP_CONFIG.read_text(encoding="utf-8"))
    fvlt_cfg = mcp_cfg["mcpServers"]["fvlt-fourier"]
    cached_schemas = sorted(p.stem for p in CACHED_SCHEMAS_DIR.glob("*.json"))
    new_since_cache = sorted(set(local_tools) - set(cached_schemas))

    # Probe Scout via ssh running Python probe against ~/.local/bin/fvlt-fourier-mcp and ~/fourier-nucleus/current/mcp_server.py
    scout_py = (
        "import json, subprocess, hashlib, pathlib; "
        "cur = pathlib.Path.home() / 'fourier-nucleus/current'; "
        "target = cur.resolve(strict=True); "
        "srv = target / 'mcp_server.py'; "
        "calls = [('initialize', {'protocolVersion':'2025-06-18','clientInfo':{'name':'scout-check','version':'1'},'capabilities':{}}), ('tools/list', {}), "
        "('tools/call', {'name':'VirasoroReadout','arguments':{'mode':'first_modes','N':720,'label':7,'cutoff':8}})]; "
        "wire = ''.join(json.dumps({'jsonrpc':'2.0','id':i,'method':m,'params':p})+'\\n' for i,(m,p) in enumerate(calls,1)); "
        "r1 = subprocess.run(['/home/saphir/sage-network-platform/env/bin/python','-B',str(srv)], input=wire, text=True, capture_output=True, check=True, timeout=45); "
        "r2 = subprocess.run([str(pathlib.Path.home()/'.local/bin/fvlt-fourier-mcp')], input=wire, text=True, capture_output=True, check=True, timeout=45); "
        "p1 = [json.loads(l)['result'] for l in r1.stdout.splitlines()]; "
        "p2 = [json.loads(l)['result'] for l in r2.stdout.splitlines()]; "
        "print(json.dumps({'target': str(target), 'mcp_server_sha256': hashlib.sha256(srv.read_bytes()).hexdigest(), "
        "'direct_info': p1[0]['serverInfo'], 'direct_tools': sorted(t['name'] for t in p1[1]['tools']), 'direct_bin7': p1[2]['structuredContent']['output_readout'], "
        "'launcher_info': p2[0]['serverInfo'], 'launcher_tools': sorted(t['name'] for t in p2[1]['tools']), 'launcher_bin7': p2[2]['structuredContent']['output_readout']}))"
    )
    scout_proc = subprocess.run(
        ["ssh", "-o", "HostKeyAlias=100.113.13.47", "-o", "BatchMode=yes", "saphir@scout.local", "python3", "-"],
        input=scout_py,
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    scout_res = json.loads(scout_proc.stdout.strip())

    result = {
        "neo": {
            "mcp_config_fvlt_fourier": fvlt_cfg,
            "local_mcp_server_path": str(LOCAL_MCP_SERVER),
            "local_mcp_server_sha256": sha256_file(LOCAL_MCP_SERVER),
            "release_mcp_server_sha256": sha256_file(RELEASE_MCP_SERVER),
            "matches_release_0_15_0_bytes": sha256_file(LOCAL_MCP_SERVER) == sha256_file(RELEASE_MCP_SERVER),
            "server_info": local_info,
            "probe_result": local_probe,
            "tool_count": len(local_tools),
            "tools": local_tools,
            "antigravity_cached_schema_count": len(cached_schemas),
            "antigravity_cached_schemas": cached_schemas,
            "tools_missing_from_session_cache": new_since_cache,
            "note": "Neo MCP server binary is v0.15.0 (26 tools); this Antigravity conversation's pre-loaded MCP schema cache still has 23 schemas until MCP refresh/new session.",
        },
        "scout": scout_res,
    }
    out_path = EVIDENCE / "scout_tool_check.json"
    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("WROTE:", out_path, out_path.stat().st_size, sha256_file(out_path))
    print("NEO_VERSION:", local_info["version"], "TOOLS:", len(local_tools), "NEW:", new_since_cache)
    print("SCOUT_VERSION:", scout_res["direct_info"]["version"], "TOOLS:", len(scout_res["direct_tools"]), "BIN7:", scout_res["direct_bin7"], "MATCH_SHA256:", scout_res["mcp_server_sha256"] == sha256_file(LOCAL_MCP_SERVER))


if __name__ == "__main__":
    main()
