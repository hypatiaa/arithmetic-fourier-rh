import DiamondWindow

namespace ClippedEdge
open DiamondWindow

/-- Exact support of the previously checked clipped column weight. -/
theorem support_iff (B lo len a j b : ℕ) :
    hits B lo len a j b ≠ 0 ↔ B < b ∧ max lo (j*a*b) < lo+len := by
  by_cases h : B < b
  · simp [hits, h, Nat.sub_eq_zero_iff_le]
  · simp [hits, h]

/-- On the reviewed window no two ends of a times-five edge are occupied. -/
theorem five_edge (a j b : ℕ) (ha : 622 ≤ a) (hj : 1 ≤ j)
    (hb : hits 2548 6494029 2548 a j b ≠ 0) :
    hits 2548 6494029 2548 a j (5*b) = 0 := by
  have hs := (support_iff ..).mp hb
  have hu : 622 ≤ j * a := le_trans ha (by simpa using Nat.mul_le_mul_right a hj)
  by_contra h
  have hv := (support_iff ..).mp h
  have hm := le_trans (Nat.mul_le_mul_right (5*b) hu) (le_max_right 6494029 (j*a*(5*b)))
  omega

/-- Only the times-three edges can save unsigned mass for these four corners.
The two expressions give the unsigned remainder after grouping the diamond
and after grouping its two times-three edges separately. -/
theorem only_three_saves (a j r : ℕ) (ha : 622 ≤ a) (hj : 1 ≤ j) :
    let w := hits 2548 6494029 2548 a j
    |difference w r| = |w r - w (3*r)| + |w (5*r) - w (15*r)| := by
  dsimp only
  let w := hits 2548 6494029 2548 a j
  change |w r - w (3*r) - w (5*r) + w (15*r)| = _
  have hn (b : ℕ) : 0 ≤ w b := by simp only [w, hits]; split <;> positivity
  have h15 (h : w (3*r) ≠ 0) : w (15*r) = 0 := by
    simpa only [← Nat.mul_assoc] using five_edge a j (3*r) ha hj h
  by_cases h : w r = 0
  · by_cases h3 : w (3*r) = 0
    · change _ = |w r - w (3*r)| + |w (5*r) - w (15*r)|
      rw [h,h3]; simp only [sub_self, abs_zero, zero_add, zero_sub]
      rw [show -w (5*r) + w (15*r) = -(w (5*r) - w (15*r)) by ring, abs_neg]
    · change _ = |w r - w (3*r)| + |w (5*r) - w (15*r)|
      rw [h,h15 h3]; simp only [zero_sub, add_zero, sub_zero, abs_neg]
      rw [abs_of_nonpos (by linarith [hn (3*r),hn (5*r)]),
          abs_of_nonneg (hn (3*r)),abs_of_nonneg (hn (5*r))]
      ring
  · have h5 := five_edge a j r ha hj h
    have hs := (support_iff ..).mp h
    have h15' : w (15*r) = 0 := by
      by_contra hh
      have hh' := (support_iff ..).mp hh
      have hu : 622 ≤ j*a := le_trans ha (by simpa using Nat.mul_le_mul_right a hj)
      have hm := le_trans (Nat.mul_le_mul_right (15*r) hu) (le_max_right 6494029 (j*a*(15*r)))
      omega
    change _ = |w r - w (3*r)| + |w (5*r) - w (15*r)|
    change w (5*r) = 0 at h5
    rw [h5, h15']; simp

end ClippedEdge
