import DNov.BimodW2

/-!
# §6.2: Proposition `prop:bimodW` (B)

If `𝐕 ≠ 0`, the regular bimodule `𝐖_r(𝐕)` is not a sum of irreducible sub-bimodules (= minimal
ideals); in particular it is not a direct sum of irreducible bimodules. A minimal ideal `I` has
`I² = I` (`I² = 0` is impossible by `lem:W` (A)), so `I ⊆ 𝐖² = 𝐊^r ⊕ 0`.
-/

set_option linter.unusedSectionVars false

namespace DNov

variable {K : Type*} [Field K] {n : ℕ} {Vs : Submodule K (Fin n → K)}

/-- irreducible sub-bimodules of the regular bimodule: minimal ideals -/
def IsMinIdeal {V : Type*} [AddCommGroup V] [Module K V] (μ : Mult K V) (N : Submodule K V) : Prop :=
  N ≠ ⊥ ∧ IsIdeal μ N ∧ ∀ N' ≤ N, IsIdeal μ N' → N' = ⊥ ∨ N' = N

lemma bicom_sq_ideal {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V}
    (h : IsDNov (0 : K) μ) {N : Submodule K V} (hN : IsIdeal μ N) : IsIdeal μ (prodSp μ N N) := by
  have lc : ∀ x y z, μ x (μ y z) = μ y (μ x z) := fun x y z => by
    have := h.1 x y z; simp at this; exact this
  intro x y hy
  refine prodSp_ind (p := fun y => μ x y ∈ prodSp μ N N ∧ μ y x ∈ prodSp μ N N)
    (by simp) ?_ ?_ ?_ hy
  · intro a b ha hb; simp only [map_add, LinearMap.add_apply]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  · intro c a ha; simp only [map_smul, LinearMap.smul_apply]
    exact ⟨Submodule.smul_mem _ _ ha.1, Submodule.smul_mem _ _ ha.2⟩
  · intro a ha b hb
    refine ⟨?_, ?_⟩
    · rw [lc]; exact mul_mem_prodSp ha (hN x b hb).1
    · rw [h.2]; exact mul_mem_prodSp (hN x a ha).2 hb

/-- **Proposition `prop:bimodW` (B)** -/
theorem prop_bimodW_B (hV : Vs ≠ ⊥) :
    ¬ ∃ s : Set (Submodule K ((Fin n → K) × Vs)), sSup s = ⊤ ∧ ∀ N ∈ s, IsMinIdeal (WAlg n Vs) N := by
  rintro ⟨s, htop, hs⟩
  apply hV
  rw [← (lem_W_sq (r := n) (Vs := Vs)).2, eq_top_iff]
  refine htop.symm.le.trans (sSup_le fun N hN => ?_)
  obtain ⟨hne, hid, hmin⟩ := hs N hN
  have hle : prodSp (WAlg n Vs) N N ≤ N := prodSp_le fun a _ b hb => (hid a b hb).1
  rcases hmin _ hle (bicom_sq_ideal lem_W_bicom hid) with h0 | h0
  · exact absurd (lem_W_noZeroSq N hid h0) hne
  · rw [← h0]; exact prodSp_mono le_top le_top

end DNov
