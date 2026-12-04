"""Print concise verified summary of evidence/tier_b_probes.json."""
import json
from pathlib import Path

data = json.loads((Path(__file__).resolve().parent / "evidence" / "tier_b_probes.json").read_text(encoding="utf-8"))
total = sum(len(data[k]) for k in ("gram_pairing", "split_iwahori", "garcia_torus", "dual_fock"))
print(f"TOTAL_PROBES: {total}")

print("\n[gram_pairing]")
for row in data["gram_pairing"]:
    r = row["result"]
    print(
        f"  {row['name']}: is_isometry={r['is_isometry']} moves={r['moves_marked']} "
        f"detects={r['pairing_detects_movement']} dir_sep={r['separates_directions']} "
        f"dir_nullity={r['direction_nullity']} res_in_dir={r['residual_in_directions']}"
    )

print("\n[split_iwahori]")
for row in data["split_iwahori"]:
    r = row["result"]
    print(
        f"  {row['name']}: p={r['p']} rank={r['rank']} depth={r['depth']} len={r['translation_length']} "
        f"iwahori_vol={r['volumes']['iwahori']} double_coset_rc={r['iwahori_double_coset_right_cosets']} "
        f"roots={len(r['root_spaces'])}"
    )

print("\n[garcia_torus]")
for row in data["garcia_torus"]:
    r = row["result"]
    print(
        f"  {row['name']}: q={r['q']} g={r['generator']} arrows={r['ambient_phase_circles']} "
        f"pairs={r['input_pairs']} tuples={r['distinct_phase_tuples']} fibre={r['pairs_per_phase_tuple']} "
        f"sum_zero={r['product_one_for_all_pairs']} terms={len(r['root_sum_terms'])}"
    )

print("\n[dual_fock]")
for row in data["dual_fock"]:
    r = row["result"]
    print(
        f"  {row['name']}: N={r['N']} prod_E={r['product']['total_energy']} "
        f"prod_topE={r['product']['top_energy']} add_E={r['additive']['total_energy']} "
        f"add_topE={r['additive']['top_energy']}"
    )
