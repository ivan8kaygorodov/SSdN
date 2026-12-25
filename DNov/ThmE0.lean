import DNov.SuperComm
import DNov.SIdentities_B

/-!
# §5: Theorem `thm:E` for `δ = 0`

By the super version of `lem:id3` (B), `(xy)(zt) = ±(zt)(xy)`; since `𝔄 = 𝔄²` and every homogeneous
element is a sum of products of homogeneous elements of the right total parity (`homog_span`),
`𝔄` is supercommutative, and `supercomm_final` applies.
-/

set_option linter.unusedSectionVars false

namespace DNov

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {δ : K} {μ : Mult K V}
  {G : Grading μ}

/-- products of homogeneous elements of total parity `i` -/
def Hs (G : Grading μ) (i : ZMod 2) : Set V :=
  {w | ∃ p q x y, x ∈ G.part p ∧ y ∈ G.part q ∧ p + q = i ∧ w = μ x y}

omit [CharZero K] in
lemma span_Hs_le (i : ZMod 2) : Submodule.span K (Hs G i) ≤ G.part i := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, q, x, y, hx, hy, rfl, rfl⟩
  exact G.mul_mem _ _ _ _ hx hy

omit [CharZero K] in
/-- if `𝔄² = 𝔄`, every homogeneous element of parity `i` lies in the span of `Hs G i` -/
lemma homog_span (hsq : prodSp μ ⊤ ⊤ = ⊤) {i : ZMod 2} {a : V} (ha : a ∈ G.part i) :
    a ∈ Submodule.span K (Hs G i) := by
  have key : ∀ v, ∃ v0 ∈ Submodule.span K (Hs G 0), ∃ v1 ∈ Submodule.span K (Hs G 1), v = v0 + v1 := by
    intro v
    have hv : v ∈ prodSp μ ⊤ ⊤ := by rw [hsq]; trivial
    refine prodSp_ind (p := fun v => ∃ v0 ∈ Submodule.span K (Hs G 0),
      ∃ v1 ∈ Submodule.span K (Hs G 1), v = v0 + v1)
      ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩ ?_ ?_ ?_ hv
    · rintro x y ⟨x0, hx0, x1, hx1, rfl⟩ ⟨y0, hy0, y1, hy1, rfl⟩
      exact ⟨x0 + y0, Submodule.add_mem _ hx0 hy0, x1 + y1, Submodule.add_mem _ hx1 hy1, by abel⟩
    · rintro c x ⟨x0, hx0, x1, hx1, rfl⟩
      exact ⟨c • x0, Submodule.smul_mem _ _ hx0, c • x1, Submodule.smul_mem _ _ hx1, smul_add _ _ _⟩
    · intro x _ y _
      obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
      obtain ⟨y0, g0, y1, g1, rfl⟩ := G.exists_decomp y
      refine ⟨μ x0 y0 + μ x1 y1, Submodule.add_mem _
          (Submodule.subset_span ⟨0, 0, x0, y0, h0, g0, by decide, rfl⟩)
          (Submodule.subset_span ⟨1, 1, x1, y1, h1, g1, by decide, rfl⟩),
        μ x0 y1 + μ x1 y0, Submodule.add_mem _
          (Submodule.subset_span ⟨0, 1, x0, y1, h0, g1, by decide, rfl⟩)
          (Submodule.subset_span ⟨1, 0, x1, y0, h1, g0, by decide, rfl⟩), ?_⟩
      simp only [map_add, LinearMap.add_apply]; abel
  obtain ⟨v0, hv0, v1, hv1, rfl⟩ := key a
  have m0 := span_Hs_le (G := G) 0 hv0
  have m1 := span_Hs_le (G := G) 1 hv1
  rcases Grading.part_cases i with rfl | rfl
  · have : v1 = 0 := G.mem_both (i := 0) (by
      have := Submodule.sub_mem _ ha m0; rwa [add_sub_cancel_left] at this) m1
    rw [this, add_zero]; exact hv0
  · have : v0 = 0 := G.mem_both (i := 0) m0 (by
      have := Submodule.sub_mem _ ha m1; rwa [add_sub_cancel_right] at this)
    rw [this, zero_add]; exact hv1

omit [CharZero K] in
lemma z2_11 : (1 : ZMod 2) + 1 = 0 := by decide

/-- supercommutativity for `δ = 0` -/
lemma scom_zero_of_bicom (hS : IsDNovSuper (0 : K) G) (hs : IsSimpleSuper G) (pa pb : ZMod 2)
    (a b : V) (ha : a ∈ G.part pa) (hb : b ∈ G.part pb) : scom μ pa pb a b = 0 := by
  have hsq := sq_top hS hs
  -- generators
  have hgen : ∀ a ∈ Hs G pa, ∀ b ∈ Hs G pb, scom μ pa pb a b = 0 := by
    rintro _ ⟨p, q, x, y, hx, hy, rfl, rfl⟩ _ ⟨r, s, z, t, hz, ht, rfl, rfl⟩
    rw [scom, sid3B hS one_ne_zero p q r s hx hy hz ht, sub_eq_zero]
    congr 1
    rcases Grading.part_cases p with rfl | rfl <;> rcases Grading.part_cases q with rfl | rfl <;>
      rcases Grading.part_cases r with rfl | rfl <;> rcases Grading.part_cases s with rfl | rfl <;>
      simp [sgn, z2_11]
  have hb' := homog_span hsq hb
  have ha' := homog_span hsq ha
  clear ha hb
  induction ha' using Submodule.span_induction with
  | mem a ha0 =>
    induction hb' using Submodule.span_induction with
    | mem b hb0 => exact hgen a ha0 b hb0
    | zero => simp [scom]
    | add b b' _ _ h1 h2 =>
      simp only [scom, map_add, LinearMap.add_apply, smul_add] at h1 h2 ⊢
      rw [add_sub_add_comm, h1, h2, add_zero]
    | smul c b _ h1 =>
      simp only [scom, map_smul, LinearMap.smul_apply] at h1 ⊢
      rw [smul_comm, ← smul_sub, h1, smul_zero]
  | zero => simp [scom]
  | add a a' _ _ h1 h2 =>
    simp only [scom, map_add, LinearMap.add_apply, smul_add] at h1 h2 ⊢
    rw [add_sub_add_comm, h1, h2, add_zero]
  | smul c a _ h1 =>
    simp only [scom, map_smul, LinearMap.smul_apply] at h1 ⊢
    rw [smul_comm, ← smul_sub, h1, smul_zero]

/-- **Theorem `thm:E`**, the case `δ = 0`: a simple bicommutative superalgebra of arbitrary dimension
has `𝔄₁ = 0` and is commutative and associative. -/
theorem thm_E_zero (hS : IsDNovSuper (0 : K) G) (hs : IsSimpleSuper G) :
    G.part 1 = ⊥ ∧ (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) :=
  supercomm_final hS hs (scom_zero_of_bicom hS hs)

end DNov
