#!/usr/bin/env python3
"""Fetch a curated, 30%-non-redundant multi-protein RCSB PDB dataset.

Excludes benchmark structures (1YRF, 1L2Y, 2F21, 2BEG) and any chain sharing
>30% 5-mer overlap or aligned sequence identity with them. Splits deterministically
into ~80% train and ~20% held-out test folds and saves data/pdb_dataset.json.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Tuple

PROJECT_DIR = Path("/home/enrique/sketchbook/renderer/FiberFold")
DATA_DIR = PROJECT_DIR / "data"
PROTEINS_JSON = DATA_DIR / "proteins.json"
OUT_JSON = DATA_DIR / "pdb_dataset.json"

EXCLUDED_PDBS = {"1YRF", "1L2Y", "2F21", "2BEG"}
MAX_PROTEINS = 180
TARGET_ENTITY_QUERY = 260

AA3_TO_1 = {
    "ALA": "A", "ARG": "R", "ASN": "N", "ASP": "D", "CYS": "C",
    "GLN": "Q", "GLU": "E", "GLY": "G", "HIS": "H", "ILE": "I",
    "LEU": "L", "LYS": "K", "MET": "M", "PHE": "F", "PRO": "P",
    "SER": "S", "THR": "T", "TRP": "W", "TYR": "Y", "VAL": "V",
    # Common protonation / seleno variants mapped conservatively
    "MSE": "M", "HSD": "H", "HSE": "H", "HSP": "H", "HID": "H",
    "HIE": "H", "HIP": "H", "CYX": "C",
}


def query_rcsb_30pct(limit: int = TARGET_ENTITY_QUERY) -> List[str]:
    """Query RCSB Search API v2 for 30%-clustered high-res single-chain proteins."""
    payload = {
        "query": {
            "type": "group",
            "logical_operator": "and",
            "nodes": [
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "rcsb_entry_info.resolution_combined",
                        "operator": "less_or_equal",
                        "value": 2.0,
                    },
                },
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "entity_poly.rcsb_sample_sequence_length",
                        "operator": "range",
                        "value": {"from": 30, "to": 120, "include_lower": True, "include_upper": True},
                    },
                },
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "entity_poly.rcsb_entity_polymer_type",
                        "operator": "exact_match",
                        "value": "Protein",
                    },
                },
                {
                    "type": "terminal",
                    "service": "text",
                    "parameters": {
                        "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                        "operator": "equals",
                        "value": 1,
                    },
                },
            ],
        },
        "return_type": "polymer_entity",
        "request_options": {
            "group_by": {
                "aggregation_method": "sequence_identity",
                "similarity_cutoff": 30,
            },
            "group_by_return_type": "representatives",
            "paginate": {"start": 0, "rows": limit},
            "sort": [{"sort_by": "rcsb_entry_info.resolution_combined", "direction": "asc"}],
        },
    }
    req = urllib.request.Request(
        "https://search.rcsb.org/rcsbsearch/v2/query",
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": "FiberFold/1.0"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    ids = [item["identifier"] for item in data.get("result_set", [])]
    return ids


def download_text(url: str, timeout: int = 20) -> Optional[str]:
    for _attempt in range(2):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "FiberFold/1.0"})
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8", errors="replace")
        except (urllib.error.URLError, TimeoutError, Exception):
            continue
    return None


def parse_pdb_first_chain(text: str) -> Optional[Tuple[str, str, List[List[float]]]]:
    """Parse first valid protein chain CA atoms from PDB format."""
    chains: Dict[str, List[Tuple[str, str, Tuple[float, float, float]]]] = {}
    seen_res: Dict[str, set] = {}
    for line in text.splitlines():
        if line.startswith("ENDMDL"):
            break
        if not line.startswith("ATOM  "):
            continue
        atom_name = line[12:16].strip()
        if atom_name != "CA":
            continue
        alt_loc = line[16]
        if alt_loc not in (" ", "A", "1"):
            continue
        res_name = line[17:20].strip()
        aa = AA3_TO_1.get(res_name)
        if aa is None:
            continue
        chain_id = line[21].strip() or "A"
        res_seq = line[22:27].strip()
        if chain_id not in chains:
            chains[chain_id] = []
            seen_res[chain_id] = set()
        if res_seq in seen_res[chain_id]:
            continue
        seen_res[chain_id].add(res_seq)
        try:
            x = float(line[30:38])
            y = float(line[38:46])
            z = float(line[46:54])
        except ValueError:
            continue
        chains[chain_id].append((res_seq, aa, (x, y, z)))

    for cid, items in chains.items():
        if not (30 <= len(items) <= 120):
            continue
        coords = [c for (_r, _aa, c) in items]
        if _chain_geometry_valid(coords):
            seq = "".join(aa for (_r, aa, _c) in items)
            return cid, seq, [[round(c[0], 3), round(c[1], 3), round(c[2], 3)] for c in coords]
    return None


def parse_cif_first_chain(text: str) -> Optional[Tuple[str, str, List[List[float]]]]:
    """Lightweight fallback parser for mmCIF _atom_site loop."""
    lines = text.splitlines()
    n = len(lines)
    i = 0
    while i < n:
        if lines[i].strip() == "loop_":
            cols: List[str] = []
            j = i + 1
            while j < n and lines[j].strip().startswith("_atom_site."):
                cols.append(lines[j].strip())
                j += 1
            if cols:
                try:
                    idx_group = cols.index("_atom_site.group_PDB")
                    idx_atom = cols.index("_atom_site.label_atom_id")
                    idx_comp = cols.index("_atom_site.label_comp_id")
                    idx_asym = cols.index("_atom_site.auth_asym_id")
                    idx_seq = cols.index("_atom_site.auth_seq_id")
                    idx_x = cols.index("_atom_site.Cartn_x")
                    idx_y = cols.index("_atom_site.Cartn_y")
                    idx_z = cols.index("_atom_site.Cartn_z")
                except ValueError:
                    return None
                idx_alt = cols.index("_atom_site.label_alt_id") if "_atom_site.label_alt_id" in cols else -1
                idx_model = cols.index("_atom_site.pdbx_PDB_model_num") if "_atom_site.pdbx_PDB_model_num" in cols else -1

                chains: Dict[str, List[Tuple[str, Tuple[float, float, float]]]] = {}
                seen_res: Dict[str, set] = {}
                k = j
                while k < n:
                    s = lines[k].strip()
                    if not s or s.startswith("#") or s == "loop_" or s.startswith("_"):
                        break
                    parts = s.split()
                    k += 1
                    if len(parts) < len(cols):
                        continue
                    if idx_model >= 0 and parts[idx_model] not in ("1", "."):
                        continue
                    if parts[idx_group] != "ATOM":
                        continue
                    if parts[idx_atom] != "CA":
                        continue
                    if idx_alt >= 0 and parts[idx_alt] not in (".", "?", "A", "1"):
                        continue
                    aa = AA3_TO_1.get(parts[idx_comp])
                    if aa is None:
                        continue
                    cid = parts[idx_asym]
                    rkey = parts[idx_seq]
                    if cid not in chains:
                        chains[cid] = []
                        seen_res[cid] = set()
                    if rkey in seen_res[cid]:
                        continue
                    seen_res[cid].add(rkey)
                    try:
                        xyz = (float(parts[idx_x]), float(parts[idx_y]), float(parts[idx_z]))
                    except ValueError:
                        continue
                    chains[cid].append((aa, xyz))
                for cid, items in chains.items():
                    if not (30 <= len(items) <= 120):
                        continue
                    coords = [c for (_aa, c) in items]
                    if _chain_geometry_valid(coords):
                        seq = "".join(aa for (aa, _c) in items)
                        return cid, seq, [[round(c[0], 3), round(c[1], 3), round(c[2], 3)] for c in coords]
                return None
        i += 1
    return None


def _chain_geometry_valid(coords: List[Tuple[float, float, float]]) -> bool:
    for idx in range(len(coords) - 1):
        dx = coords[idx + 1][0] - coords[idx][0]
        dy = coords[idx + 1][1] - coords[idx][1]
        dz = coords[idx + 1][2] - coords[idx][2]
        d = math.sqrt(dx * dx + dy * dy + dz * dz)
        if d < 2.5 or d > 4.6:
            return False
    return True


def compute_rg(coords: List[List[float]]) -> float:
    n = len(coords)
    cx = sum(c[0] for c in coords) / n
    cy = sum(c[1] for c in coords) / n
    cz = sum(c[2] for c in coords) / n
    s2 = sum((c[0] - cx) ** 2 + (c[1] - cy) ** 2 + (c[2] - cz) ** 2 for c in coords)
    return round(math.sqrt(s2 / n), 3)


def max_kmer_or_align_overlap(seq: str, ref_seqs: Dict[str, str]) -> float:
    """Zero-leakage sequence similarity guard: 5-mer overlap & ungapped slide identity."""
    best = 0.0
    kmers = {seq[i:i + 5] for i in range(max(0, len(seq) - 4))}
    for _rid, rseq in ref_seqs.items():
        if kmers:
            r_kmers = {rseq[i:i + 5] for i in range(max(0, len(rseq) - 4))}
            if r_kmers:
                ov = len(kmers & r_kmers) / float(min(len(kmers), len(r_kmers)))
                if ov > best:
                    best = ov
        # Ungapped local slide identity normalized by shorter length
        min_len = min(len(seq), len(rseq))
        for shift in range(-len(rseq) + 10, len(seq) - 9):
            matches = 0
            for idx in range(len(seq)):
                ridx = idx - shift
                if 0 <= ridx < len(rseq) and seq[idx] == rseq[ridx]:
                    matches += 1
            ident = matches / float(min_len)
            if ident > best:
                best = ident
    return best


def fetch_one(entity_id: str) -> Optional[Tuple[str, str, str, List[List[float]]]]:
    pdb_id = entity_id.split("_")[0].upper()
    if pdb_id in EXCLUDED_PDBS:
        return None
    pdb_text = download_text(f"https://files.rcsb.org/download/{pdb_id}.pdb")
    parsed = parse_pdb_first_chain(pdb_text) if pdb_text else None
    if parsed is None:
        cif_text = download_text(f"https://files.rcsb.org/download/{pdb_id}.cif")
        if cif_text:
            parsed = parse_cif_first_chain(cif_text)
    if parsed is None:
        return None
    cid, seq, coords = parsed
    return pdb_id, cid, seq, coords


def main() -> None:
    with open(PROTEINS_JSON, "r", encoding="utf-8") as f:
        bench = json.load(f)
    ref_seqs = {k: str(v["sequence"]) for k, v in bench.items()}

    print(f"Querying RCSB Search API v2 (<=2.0 A, 30-120 res, 30% identity clusters)...")
    entity_ids = query_rcsb_30pct(TARGET_ENTITY_QUERY)
    print(f"RCSB returned {len(entity_ids)} representative entities.")

    candidates = []
    with ThreadPoolExecutor(max_workers=12) as pool:
        futs = {pool.submit(fetch_one, eid): eid for eid in entity_ids}
        for fut in as_completed(futs):
            res = fut.result()
            if res is not None:
                candidates.append(res)

    # Sort deterministically by PDB ID so dataset curation is reproducible
    candidates.sort(key=lambda x: x[0])

    entries = []
    rejected_leakage = 0
    seen_seqs = set()
    for pdb_id, cid, seq, coords in candidates:
        if seq in seen_seqs:
            continue
        overlap = max_kmer_or_align_overlap(seq, ref_seqs)
        if overlap > 0.30:
            rejected_leakage += 1
            continue
        seen_seqs.add(seq)
        # Deterministic 80/20 split using SHA256(pdb_id) mod 5 == 0 -> test
        h_int = int(hashlib.sha256(pdb_id.encode("ascii")).hexdigest()[:8], 16)
        split = "test" if (h_int % 5 == 0) else "train"
        # Center coordinates around origin cleanly
        n = len(coords)
        cx = sum(c[0] for c in coords) / n
        cy = sum(c[1] for c in coords) / n
        cz = sum(c[2] for c in coords) / n
        centered = [[round(c[0] - cx, 3), round(c[1] - cy, 3), round(c[2] - cz, 3)] for c in coords]
        entries.append({
            "id": pdb_id,
            "chain": cid,
            "split": split,
            "sequence": seq,
            "n": n,
            "native_rg": compute_rg(centered),
            "coords": centered,
        })
        if len(entries) >= MAX_PROTEINS:
            break

    n_train = sum(1 for e in entries if e["split"] == "train")
    n_test = sum(1 for e in entries if e["split"] == "test")

    out_obj = {
        "meta": {
            "source": "RCSB PDB Search API v2 (resolution <= 2.0 A, 30-120 res, 30% sequence-identity clusters)",
            "excluded_benchmarks": sorted(EXCLUDED_PDBS),
            "rejected_leakage": rejected_leakage,
            "total_proteins": len(entries),
            "train_count": n_train,
            "test_count": n_test,
        },
        "proteins": entries,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(out_obj, f, separators=(",", ":"))

    size_kb = os.path.getsize(OUT_JSON) / 1024.0
    print(
        f"Saved {len(entries)} non-redundant PDB chains to {OUT_JSON} ({size_kb:.1f} KB): "
        f"{n_train} train, {n_test} test, {rejected_leakage} rejected by >30% benchmark overlap."
    )


if __name__ == "__main__":
    main()
