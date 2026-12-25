import DNov.OneDim
import DNov.WIso

/-!
# §6.2: Proposition `prop:bimodW` (A): irreducible bicommutative bimodules over `𝐖_r(𝐕)`

Every irreducible bimodule is one-dimensional and isomorphic to `𝓜_i` (`ℓ = ψ_i`, `r = λ_i`),
`𝓜^ℓ_μ` (`ℓ = μ∘π`, `r = 0`) or `𝓜^r_ν` (`ℓ = 0`, `r = ν∘π`, `ν ≠ 0`).
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {Vs : Submodule K (Fin n → K)}
  {M : Type*} [AddCommGroup M] [Module K M]
  {ℓ ρ : ((Fin n → K) × Vs) →ₗ[K] End K M}

/-- invariant subspaces of a bimodule -/
def IsInv {A : Type*} [AddCommGroup A] [Module K A] (ℓ ρ : A →ₗ[K] End K M) (N : Submodule K M) :
    Prop := ∀ x, ∀ u ∈ N, ℓ x u ∈ N ∧ ρ x u ∈ N

/-- an irreducible bimodule -/
def IsIrredBimod {A : Type*} [AddCommGroup A] [Module K A] (ℓ ρ : A →ₗ[K] End K M) : Prop :=
  (⊤ : Submodule K M) ≠ ⊥ ∧ ∀ N, IsInv ℓ ρ N → N = ⊥ ∨ N = ⊤

omit [IsAlgClosed K] in
lemma W_ff (i j : Fin n) : WAlg n Vs (fW i) (fW j) = if i = j then fW i else 0 := by
  split_ifs with hij
  · subst hij; ext k <;> simp [Pi.single_apply]
  · ext k <;> simp [Pi.single_apply] <;> intro h1 h2 <;> exact hij (h2.symm.trans h1)
omit [IsAlgClosed K] in
lemma W_uf (v : Vs) (i : Fin n) : WAlg n Vs (0, v) (fW i) = (v : Fin n → K) i • fW i := by
  ext k <;> simp [Pi.single_apply]; split_ifs with h <;> simp [h]
omit [IsAlgClosed K] in
lemma W_fu (v : Vs) (i : Fin n) : WAlg n Vs (fW i) (0, v) = 0 := by ext <;> simp
omit [IsAlgClosed K] in
lemma W_uu (v w : Vs) : WAlg n Vs (0, v) (0, w) = 0 := by ext <;> simp
omit [IsAlgClosed K] in
lemma W_decomp (x : (Fin n → K) × Vs) : x = ∑ j, x.1 j • fW j + (0, x.2) := by
  ext k
  · simp [fW, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [fW, Prod.snd_sum]

omit [IsAlgClosed K] in
/-- on a one-dimensional space every operator is a scalar -/
lemma scalar_of_finrank_one (h1 : finrank K M = 1) (T : End K M) : ∃ c : K, T = c • 1 := by
  haveI := Module.finite_of_finrank_eq_succ h1
  set b := finBasisOfFinrankEq K M h1
  refine ⟨b.coord 0 (T (b 0)), b.ext fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  conv_lhs => rw [← b.sum_repr (T (b 0))]
  simp

section

variable (h : IsBimod (0 : K) (WAlg n Vs) ℓ ρ)
include h

omit [IsAlgClosed K] in
lemma bmL (x y) : ℓ (WAlg n Vs x y) = ρ y * ℓ x := (bimod_bm h x y).2.2.1
omit [IsAlgClosed K] in
lemma bmR (x y) : ρ (WAlg n Vs x y) = ℓ x * ρ y := (bimod_bm h x y).2.2.2

omit [IsAlgClosed K] in
lemma LiRi (i : Fin n) : ℓ (fW i) = ρ (fW i) * ℓ (fW i) := by
  rw [← bmL h, W_ff, if_pos rfl]
omit [IsAlgClosed K] in
lemma RiLi (i : Fin n) : ρ (fW i) = ℓ (fW i) * ρ (fW i) := by
  rw [← bmR h, W_ff, if_pos rfl]
omit [IsAlgClosed K] in
lemma RjLi {i j : Fin n} (hij : i ≠ j) : ρ (fW j) * ℓ (fW i) = 0 := by
  rw [← bmL h, W_ff, if_neg hij, map_zero]
omit [IsAlgClosed K] in
lemma LjRi {i j : Fin n} (hij : i ≠ j) : ℓ (fW j) * ρ (fW i) = 0 := by
  rw [← bmR h, W_ff, if_neg (Ne.symm hij), map_zero]
omit [IsAlgClosed K] in
lemma Li_idem (i : Fin n) : ℓ (fW i) * ℓ (fW i) = ℓ (fW i) := by
  calc ℓ (fW i) * ℓ (fW i) = ℓ (fW i) * (ρ (fW i) * ℓ (fW i)) := by rw [← LiRi h i]
    _ = ℓ (fW i) * ρ (fW i) * ℓ (fW i) := (mul_assoc _ _ _).symm
    _ = ℓ (fW i) := by rw [← RiLi h i, ← LiRi h i]
omit [IsAlgClosed K] in
lemma Ri_idem (i : Fin n) : ρ (fW i) * ρ (fW i) = ρ (fW i) := by
  calc ρ (fW i) * ρ (fW i) = ρ (fW i) * (ℓ (fW i) * ρ (fW i)) := by rw [← RiLi h i]
    _ = ρ (fW i) * ℓ (fW i) * ρ (fW i) := (mul_assoc _ _ _).symm
    _ = ρ (fW i) := by rw [← LiRi h i, ← RiLi h i]

end

end DNov
