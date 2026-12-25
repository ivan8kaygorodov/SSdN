import DNov.DiagModel

/-!
# §2.2: root decomposition with respect to a subspace of right multiplications

For a superalgebra the root decomposition is taken with respect to the even right
multiplications. We work with a subspace `P ⊆ V` whose right multiplications commute with *all*
right multiplications (`PComm μ P`); for superalgebras `P = 𝔄₀` (`lem:sop`), for algebras `P = 𝔄`.

* `prs μ P χ` — the root subspace of `χ : P → K`; `prsD` for `χ ∈ P*`;
* `prs_decomp` — `𝔄 = ⊕ 𝔄_λ`, finitely many roots;
* `prs_invariant` — all right multiplications preserve every root subspace;
* `prs_linear` — roots are linear.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- the right multiplications by `P` commute with all right multiplications -/
def PComm (μ : Mult K V) (P : Submodule K V) : Prop :=
  ∀ p ∈ P, ∀ y, R μ p * R μ y = R μ y * R μ p

variable {μ : Mult K V} {P : Submodule K V}

/-- the root subspace of `χ : P → K` -/
def prs (μ : Mult K V) (P : Submodule K V) (χ : P → K) : Submodule K V :=
  ⨅ p : P, (R μ p).maxGenEigenspace (χ p)

/-- the root subspace of `λ ∈ P*` -/
def prsD (μ : Mult K V) (P : Submodule K V) (l : Module.Dual K P) : Submodule K V := prs μ P l

lemma mem_prs {χ : P → K} {x : V} :
    x ∈ prs μ P χ ↔ ∀ p : P, ∃ k : ℕ, ((R μ p - χ p • (1 : End K V)) ^ k) x = 0 := by
  simp [prs]

lemma prs_invariant (hP : PComm μ P) (χ : P → K) (y : V) {x : V} (hx : x ∈ prs μ P χ) :
    μ x y ∈ prs μ P χ := by
  simp only [prs, Submodule.mem_iInf] at hx ⊢
  intro p
  exact mapsTo_maxGenEigenspace_of_comm (hP p p.2 y) (χ p) (hx p)

lemma prs_indep (hP : PComm μ P) : iSupIndep (prs μ P) :=
  independent_iInf_maxGenEigenspace_of_forall_mapsTo _
    fun i j φ => mapsTo_maxGenEigenspace_of_comm (hP j j.2 i) φ

lemma prs_iSup_eq_top [IsAlgClosed K] [FiniteDimensional K V] (hP : PComm μ P) :
    ⨆ χ, prs μ P χ = ⊤ :=
  iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute _
    (fun i j _ => hP i i.2 j) fun i => iSup_maxGenEigenspace_eq_top _

theorem prs_linear (hP : PComm μ P) {χ : P → K} {x : V} (hx : x ∈ prs μ P χ) (h0 : x ≠ 0) :
    (∀ y z, χ (y + z) = χ y + χ z) ∧ ∀ (c : K) y, χ (c • y) = c * χ y := by
  rw [mem_prs] at hx
  constructor
  · intro y z
    obtain ⟨k1, h1⟩ := hx y
    obtain ⟨k2, h2⟩ := hx z
    obtain ⟨k3, h3⟩ := hx (y + z)
    have hc : Commute (R μ y - χ y • (1 : End K V)) (R μ z - χ z • (1 : End K V)) := by
      have := hP y y.2 z
      simp only [Commute, SemiconjBy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, this]
      module
    have hs := pow_add_apply_eq_zero hc (pow_apply_eq_zero_of_le h1 (le_max_left k1 k2))
      (pow_apply_eq_zero_of_le h2 (le_max_right k1 k2))
    have e : R μ y - χ y • (1 : End K V) + (R μ z - χ z • (1 : End K V)) =
        R μ ((y + z : P) : V) - (χ y + χ z) • (1 : End K V) := by
      rw [Submodule.coe_add, R_add]; module
    rw [e] at hs
    exact eig_unique h0 ((mem_maxGenEigenspace _ _ _).2 ⟨k3, h3⟩)
      ((mem_maxGenEigenspace _ _ _).2 ⟨_, hs⟩)
  · intro c y
    obtain ⟨k1, h1⟩ := hx y
    obtain ⟨k2, h2⟩ := hx (c • y)
    have e : R μ ((c • y : P) : V) - (c * χ y) • (1 : End K V) =
        c • (R μ y - χ y • (1 : End K V)) := by
      rw [Submodule.coe_smul, R_smul]; module
    refine eig_unique h0 ((mem_maxGenEigenspace _ _ _).2 ⟨k2, h2⟩)
      ((mem_maxGenEigenspace _ _ _).2 ⟨k1, ?_⟩)
    rw [e, smul_pow, LinearMap.smul_apply, h1, smul_zero]

def prs_toDual (hP : PComm μ P) {χ : P → K} {x : V} (hx : x ∈ prs μ P χ) (h0 : x ≠ 0) :
    Module.Dual K P where
  toFun := χ
  map_add' := (prs_linear hP hx h0).1
  map_smul' := (prs_linear hP hx h0).2

theorem prs_decomp [IsAlgClosed K] [FiniteDimensional K V] (hP : PComm μ P) :
    iSup (prsD μ P) = ⊤ ∧ iSupIndep (prsD μ P) ∧ Set.Finite {l | prsD μ P l ≠ ⊥} := by
  have hind : iSupIndep (prsD μ P) :=
    (prs_indep hP).comp (fun a b h => LinearMap.ext (congrFun h))
  refine ⟨?_, hind, ?_⟩
  · refine eq_top_iff.2 ((prs_iSup_eq_top hP).symm.le.trans (iSup_le fun χ => ?_))
    by_cases h : prs μ P χ = ⊥
    · rw [h]; exact bot_le
    · obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      exact le_iSup_of_le (prs_toDual hP hx h0) le_rfl
  · haveI := hind.fintypeNeBotOfFiniteDimensional
    exact Set.finite_coe_iff.1 (Finite.of_fintype { i : Module.Dual K P // prsD μ P i ≠ ⊥ })

end DNov
