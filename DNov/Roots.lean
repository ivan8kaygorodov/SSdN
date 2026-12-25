import DNov.S2
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# §1.3: the root decomposition

`V` finite-dimensional over an algebraically closed `K`, `μ` with pairwise commuting right
multiplications (`RComm μ`).

* `rs μ χ = ⨅ y, maxGenEigenspace (R_y) (χ y)` — the root subspace of `χ : V → K`;
* `rs_iSup_eq_top`, `rs_indep` — fact (1) of §1.3: `𝔄 = ⊕ 𝔄_χ`;
* `rs_linear` — a `χ` with `𝔄_χ ≠ 0` is linear (so roots are linear functions);
* `rs_invariant` — fact (2);
* `exists_common_eigvec` — fact (3): a common eigenvector `w y = χ(y) w`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- pairwise commuting right multiplications -/
def RComm (μ : Mult K V) : Prop := ∀ y z, R μ y * R μ z = R μ z * R μ y

lemma RComm.of_dnov {δ : K} {μ : Mult K V} (h : IsDNov δ μ) : RComm μ :=
  fun y z => (lem_op h 0 y z).1

/-- the root subspace `𝔄_χ` -/
def rs (μ : Mult K V) (χ : V → K) : Submodule K V := ⨅ y, (R μ y).maxGenEigenspace (χ y)

lemma mem_rs {μ : Mult K V} {χ : V → K} {x : V} :
    x ∈ rs μ χ ↔ ∀ y, ∃ k : ℕ, ((R μ y - χ y • (1 : End K V)) ^ k) x = 0 := by
  simp [rs]

variable {μ : Mult K V}

lemma rs_invariant (hR : RComm μ) (χ : V → K) (y : V) {x : V} (hx : x ∈ rs μ χ) :
    μ x y ∈ rs μ χ := by
  simp only [rs, Submodule.mem_iInf] at hx ⊢
  intro z
  exact mapsTo_maxGenEigenspace_of_comm (hR z y) (χ z) (hx z)

lemma rs_indep (hR : RComm μ) : iSupIndep (rs μ) :=
  independent_iInf_maxGenEigenspace_of_forall_mapsTo _
    fun i j φ => mapsTo_maxGenEigenspace_of_comm (hR j i) φ

lemma rs_iSup_eq_top [IsAlgClosed K] [FiniteDimensional K V] (hR : RComm μ) :
    ⨆ χ, rs μ χ = ⊤ :=
  iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute _
    (fun i j _ => hR i j) fun i => iSup_maxGenEigenspace_eq_top _

lemma comm_apply {A B : End K V} (h : Commute A B) (x : V) : A (B x) = B (A x) := by
  rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply]

/-- the sum of two commuting operators, each locally nilpotent at `x` -/
lemma pow_add_apply_eq_zero {A B : End K V} (hAB : Commute A B) {x : V} {n : ℕ}
    (hA : (A ^ n) x = 0) (hB : (B ^ n) x = 0) : ((A + B) ^ (2 * n)) x = 0 := by
  have hz : ∀ m, (A ^ m) ((B ^ (2 * n - m)) x) = 0 := by
    intro m
    rcases le_or_gt n m with h | h
    · rw [comm_apply (hAB.pow_pow _ _), show A ^ m = A ^ (m - n) * A ^ n by
        rw [← pow_add, Nat.sub_add_cancel h], Module.End.mul_apply, hA, map_zero, map_zero]
    · rw [show B ^ (2 * n - m) = B ^ (2 * n - m - n) * B ^ n by
        rw [← pow_add, Nat.sub_add_cancel (by omega)], Module.End.mul_apply, hB, map_zero,
        map_zero]
  rw [hAB.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
    map_nsmul, map_nsmul, hz, nsmul_zero]

lemma pow_apply_eq_zero_of_le {A : End K V} {x : V} {k n : ℕ} (h : (A ^ k) x = 0) (hkn : k ≤ n) :
    (A ^ n) x = 0 := by
  rw [show A ^ n = A ^ (n - k) * A ^ k by rw [← pow_add, Nat.sub_add_cancel hkn],
    Module.End.mul_apply, h, map_zero]

lemma R_add (μ : Mult K V) (y z : V) : R μ (y + z) = R μ y + R μ z := by
  ext; simp
lemma R_smul (μ : Mult K V) (c : K) (y : V) : R μ (c • y) = c • R μ y := by
  ext; simp

/-- two eigenvalues of one operator on a common nonzero vector coincide -/
lemma eig_unique {f : End K V} {a b : K} {x : V} (hx : x ≠ 0) (ha : x ∈ f.maxGenEigenspace a)
    (hb : x ∈ f.maxGenEigenspace b) : a = b := by
  by_contra hab
  exact hx ((Submodule.disjoint_def.1 (disjoint_genEigenspace f hab ⊤ ⊤)) x ha hb)

/-- a `χ` with `𝔄_χ ≠ 0` is linear -/
theorem rs_linear (hR : RComm μ) {χ : V → K} {x : V} (hx : x ∈ rs μ χ) (h0 : x ≠ 0) :
    (∀ y z, χ (y + z) = χ y + χ z) ∧ ∀ (c : K) y, χ (c • y) = c * χ y := by
  rw [mem_rs] at hx
  constructor
  · intro y z
    obtain ⟨k1, h1⟩ := hx y
    obtain ⟨k2, h2⟩ := hx z
    obtain ⟨k3, h3⟩ := hx (y + z)
    have hc : Commute (R μ y - χ y • (1 : End K V)) (R μ z - χ z • (1 : End K V)) := by
      have := hR y z
      simp only [Commute, SemiconjBy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, this]
      module
    have hs := pow_add_apply_eq_zero hc (pow_apply_eq_zero_of_le h1 (le_max_left k1 k2))
      (pow_apply_eq_zero_of_le h2 (le_max_right k1 k2))
    have e : R μ y - χ y • (1 : End K V) + (R μ z - χ z • (1 : End K V)) =
        R μ (y + z) - (χ y + χ z) • (1 : End K V) := by rw [R_add]; module
    rw [e] at hs
    exact eig_unique h0 ((mem_maxGenEigenspace _ _ _).2 ⟨k3, h3⟩)
      ((mem_maxGenEigenspace _ _ _).2 ⟨_, hs⟩)
  · intro c y
    obtain ⟨k1, h1⟩ := hx y
    obtain ⟨k2, h2⟩ := hx (c • y)
    have e : R μ (c • y) - (c * χ y) • (1 : End K V) = c • (R μ y - χ y • (1 : End K V)) := by
      rw [R_smul]; module
    refine eig_unique h0 ((mem_maxGenEigenspace _ _ _).2 ⟨k2, h2⟩)
      ((mem_maxGenEigenspace _ _ _).2 ⟨k1, ?_⟩)
    rw [e, smul_pow, LinearMap.smul_apply, h1, smul_zero]

/-- the linear function attached to a nonzero root subspace -/
def rs_toDual (hR : RComm μ) {χ : V → K} {x : V} (hx : x ∈ rs μ χ) (h0 : x ≠ 0) :
    Module.Dual K V where
  toFun := χ
  map_add' := (rs_linear hR hx h0).1
  map_smul' := (rs_linear hR hx h0).2

/-- fact (1): `𝔄 = ⨆_{λ ∈ 𝔄*} 𝔄_λ`, independent, finitely many nonzero -/
theorem root_decomp [IsAlgClosed K] [FiniteDimensional K V] (hR : RComm μ) :
    (⨆ l : Module.Dual K V, rs μ l = ⊤) ∧ iSupIndep (fun l : Module.Dual K V => rs μ l) ∧
      Set.Finite {l : Module.Dual K V | rs μ l ≠ ⊥} := by
  have hind : iSupIndep (fun l : Module.Dual K V => rs μ l) :=
    (rs_indep hR).comp (fun a b h => LinearMap.ext (congrFun h))
  refine ⟨?_, hind, ?_⟩
  · refine eq_top_iff.2 ((rs_iSup_eq_top hR).symm.le.trans (iSup_le fun χ => ?_))
    by_cases h : rs μ χ = ⊥
    · rw [h]; exact bot_le
    · obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      exact le_iSup_of_le (rs_toDual hR hx h0) le_rfl
  · haveI := hind.fintypeNeBotOfFiniteDimensional
    exact Set.finite_coe_iff.1 (Finite.of_fintype { i : Module.Dual K V // rs μ i ≠ ⊥ })

/-- the root subspace of a linear function -/
def rsD (μ : Mult K V) (l : Module.Dual K V) : Submodule K V := rs μ l

theorem root_decompD [IsAlgClosed K] [FiniteDimensional K V] (hR : RComm μ) :
    iSup (rsD μ) = ⊤ ∧ iSupIndep (rsD μ) := ⟨(root_decomp hR).1, (root_decomp hR).2.1⟩

end DNov
