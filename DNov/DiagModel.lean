import DNov.KeyLemma
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Lie.LieTheorem

/-!
# §2.1: `lem:nov` and `lem:diag`

* `mulK` — the one-dimensional algebra `ℂ` (`K` with its multiplication);
* `diag_model` — the core of `lem:diag`: a simple `δ`-Novikov algebra with `xy = λ(y) E x`, `E`
  diagonalizable and injective, `λ ≠ 0`, is `≅ ℂ`, or `δ = −1` and it is `≅ 𝐒₂`;
* `lem_diag` — Lemma `lem:diag` (right multiplications act on every root subspace as scalars);
* `lem_nov_A`, `lem_nov_B`, `lem_nov_simple` — Lemma `lem:nov`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- the algebra `ℂ` -/
def mulK (K : Type*) [Field K] : Mult K K := LinearMap.mul K K

@[simp] lemma mulK_apply (a b : K) : mulK K a b = a * b := rfl

/-- an isomorphism from a bijective multiplicative linear map -/
lemma isom_of_bij {W : Type*} [AddCommGroup W] [Module K W] {ν : Mult K W} {μ : Mult K V}
    (f : W →ₗ[K] V) (hf : Function.Bijective f) (hm : ∀ a b, f (ν a b) = μ (f a) (f b)) :
    Isom μ ν := by
  let e := LinearEquiv.ofBijective f hf
  refine ⟨⟨e.symm, fun x y => ?_⟩⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = f (ν (e.symm x) (e.symm y))
  rw [hm]
  change _ = μ (e (e.symm x)) (e (e.symm y))
  simp

section model

variable {δ : K} {μ : Mult K V} (l : Module.Dual K V) (E : End K V)

/-- The core of Lemma `lem:diag`. -/
theorem diag_model [FiniteDimensional K V] (h : IsDNov δ μ) (hS : IsSimple μ) (hl : l ≠ 0)
    (hmul : ∀ x y, μ x y = l y • E x) (hdiag : ⨆ c, E.eigenspace c = ⊤)
    (hinj : ∀ c, E.eigenspace c ≠ ⊥ → c ≠ 0) :
    Isom μ (mulK K) ∨ (δ = -1 ∧ Isom μ (S2 (K := K))) := by
  -- the ideal `{x : λ(E^j x) = 0}` is zero
  let I : Submodule K V := ⨅ j : ℕ, LinearMap.ker (l ∘ₗ (E ^ j))
  have hmemI : ∀ x, x ∈ I ↔ ∀ j : ℕ, l ((E ^ j) x) = 0 := fun x => by simp [I]
  have hIideal : IsIdeal μ I := by
    intro y x hx
    rw [hmul, hmul]
    have hl0 : l x = 0 := by simpa using (hmemI x).1 hx 0
    refine ⟨by rw [hl0, zero_smul]; exact I.zero_mem, I.smul_mem _ ((hmemI _).2 fun j => ?_)⟩
    rw [← Module.End.mul_apply, ← pow_succ]; exact (hmemI x).1 hx (j + 1)
  have hI0 : I = ⊥ := by
    rcases hS.2 I hIideal with h0 | htop
    · exact h0
    · exfalso; apply hl; ext x
      have : x ∈ I := htop ▸ Submodule.mem_top
      simpa using (hmemI x).1 this 0
  have heig : ∀ c x, x ∈ E.eigenspace c → l x = 0 → x = 0 := by
    intro c x hx hlx
    have : x ∈ I := (hmemI x).2 fun j => by
      have : (E ^ j) x = c ^ j • x := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul,
            Module.End.mem_eigenspace_iff.1 hx, smul_smul, pow_succ]
      rw [this, map_smul, hlx, smul_zero]
    rwa [hI0, Submodule.mem_bot] at this
  -- normalized eigenvectors
  have hnorm : ∀ c, E.eigenspace c ≠ ⊥ → ∃ x ∈ E.eigenspace c, l x = 1 := by
    intro c hc
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    have hlx : l x ≠ 0 := fun h' => h0 (heig c x hx h')
    exact ⟨(l x)⁻¹ • x, Submodule.smul_mem _ _ hx, by simp [hlx]⟩
  have hline : ∀ c x, x ∈ E.eigenspace c → l x = 1 → ∀ v ∈ E.eigenspace c, v = l v • x := by
    intro c x hx hlx v hv
    have := heig c (v - l v • x) (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hx)) (by simp [hlx])
    exact sub_eq_zero.1 this
  have hdisj : ∀ c c' (x : V), c ≠ c' → x ∈ E.eigenspace c → x ∈ E.eigenspace c' → x = 0 := by
    intro c c' x hcc hx hx'
    have := (Module.End.mem_eigenspace_iff.1 hx).symm.trans (Module.End.mem_eigenspace_iff.1 hx')
    have : (c - c') • x = 0 := by rw [sub_smul, this, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hcc)
  -- two eigenvalues: the relation from (eq:dnov)
  have hrel : ∀ c c' x x', c ≠ c' → x ∈ E.eigenspace c → x' ∈ E.eigenspace c' → l x = 1 →
      l x' = 1 → c' = δ * c := by
    intro c c' x x' hcc hx hx' hlx hlx'
    have hEx := Module.End.mem_eigenspace_iff.1 hx
    have hEx' := Module.End.mem_eigenspace_iff.1 hx'
    have := h.1 x x' x
    simp only [hmul, map_smul, LinearMap.smul_apply, hEx, hEx', hlx, hlx', one_smul, smul_smul,
      mul_one, one_mul] at this
    -- `c(δc − c') x = c'(δc' − c) x'`
    have e : (c * (δ * c - c')) • x = (c' * (δ * c' - c)) • x' := by
      linear_combination (norm := module) this
    have h1 : (c * (δ * c - c')) • x = 0 := hdisj c c' _ hcc (Submodule.smul_mem _ _ hx)
      (e ▸ Submodule.smul_mem _ _ hx')
    have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hlx
    have hc : c ≠ 0 := hinj c (fun hb => hx0 (by rw [hb] at hx; simpa using hx))
    rcases mul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hx0) with h2 | h2
    · exact absurd h2 hc
    · linear_combination -h2
  -- some eigenvalue
  have hV : (⊤ : Submodule K V) ≠ ⊥ := by
    intro h0; apply hS.1; ext x y
    have : x ∈ (⊤ : Submodule K V) := trivial
    rw [h0, Submodule.mem_bot] at this; simp [this]
  obtain ⟨c0, hc0⟩ : ∃ c, E.eigenspace c ≠ ⊥ := by
    by_contra hcon; push Not at hcon
    apply hV; rw [← hdiag]; simp [hcon]
  obtain ⟨x0, hx0, hlx0⟩ := hnorm c0 hc0
  have hc0' := hinj c0 hc0
  have hEx0 := Module.End.mem_eigenspace_iff.1 hx0
  by_cases hone : ∀ c, E.eigenspace c ≠ ⊥ → c = c0
  · left
    have hall : ∀ v : V, v ∈ E.eigenspace c0 := by
      intro v
      have hv : v ∈ ⨆ c, E.eigenspace c := hdiag ▸ Submodule.mem_top
      refine (iSup_le fun c => ?_ : (⨆ c, E.eigenspace c) ≤ E.eigenspace c0) hv
      by_cases hc : E.eigenspace c = ⊥
      · rw [hc]; exact bot_le
      · rw [hone c hc]
    set e := c0⁻¹ • x0
    have hle : l e = c0⁻¹ := by simp [e, hlx0]
    have hEe : E e = c0 • e := by simp [e, hEx0, smul_smul, mul_comm]
    have he0 : e ≠ 0 := fun h0 => by
      have := congrArg l h0; rw [hle, map_zero] at this; exact inv_ne_zero hc0' this
    refine isom_of_bij (LinearMap.toSpanSingleton K V e) ⟨fun a b hab => ?_, fun v => ?_⟩
      (fun a b => ?_)
    · simp only [LinearMap.toSpanSingleton_apply] at hab
      exact smul_left_injective K he0 hab
    · refine ⟨l v * c0, ?_⟩
      simp only [LinearMap.toSpanSingleton_apply, e, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hc0', mul_one]
      exact (hline c0 x0 hx0 hlx0 v (hall v)).symm
    · simp only [LinearMap.toSpanSingleton_apply, mulK_apply, map_smul, LinearMap.smul_apply,
        hmul e e, hle, hEe, smul_smul]
      rw [show b * (a * (c0⁻¹ * c0)) = a * b by field_simp]
  · right
    push Not at hone
    obtain ⟨c1, hc1, hne⟩ := hone
    obtain ⟨x1, hx1, hlx1⟩ := hnorm c1 hc1
    have hEx1 := Module.End.mem_eigenspace_iff.1 hx1
    have r1 := hrel c0 c1 x0 x1 (Ne.symm hne) hx0 hx1 hlx0 hlx1
    have r2 := hrel c1 c0 x1 x0 hne hx1 hx0 hlx1 hlx0
    have hδ2 : (δ - 1) * (δ + 1) = 0 := by
      have : c0 * ((δ - 1) * (δ + 1)) = 0 := by linear_combination -r2 - δ * r1
      exact (mul_eq_zero.1 this).resolve_left hc0'
    have hδ : δ = -1 := by
      rcases mul_eq_zero.1 hδ2 with h1 | h1
      · exfalso; apply hne; rw [r1, show δ = 1 by linear_combination h1, one_mul]
      · linear_combination h1
    refine ⟨hδ, ?_⟩
    have hc1 : c1 = -c0 := by rw [r1, hδ]; ring
    have htwo : ∀ c, E.eigenspace c ≠ ⊥ → c = c0 ∨ c = c1 := by
      intro c hc
      by_cases hcc : c = c0
      · exact Or.inl hcc
      · right
        obtain ⟨x, hx, hlx⟩ := hnorm c hc
        rw [hrel c0 c x0 x (Ne.symm hcc) hx0 hx hlx0 hlx, hδ, hc1]; ring
    have hall : ∀ v : V, v ∈ E.eigenspace c0 ⊔ E.eigenspace c1 := by
      intro v
      have hv : v ∈ ⨆ c, E.eigenspace c := hdiag ▸ Submodule.mem_top
      refine (iSup_le fun c => ?_ : (⨆ c, E.eigenspace c) ≤ _) hv
      by_cases hc : E.eigenspace c = ⊥
      · rw [hc]; exact bot_le
      · rcases htwo c hc with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
    set ep := c0⁻¹ • x0
    set em := c0⁻¹ • x1
    have hlp : l ep = c0⁻¹ := by simp [ep, hlx0]
    have hlm : l em = c0⁻¹ := by simp [em, hlx1]
    have hEp : E ep = c0 • ep := by simp [ep, hEx0, smul_smul, mul_comm]
    have hEm : E em = -(c0 • em) := by simp [em, hEx1, hc1, smul_smul, mul_comm]
    let f : (K × K) →ₗ[K] V := (LinearMap.fst K K K).smulRight ep + (LinearMap.snd K K K).smulRight em
    have hf : ∀ a b : K, f (a, b) = a • ep + b • em := fun a b => by simp [f]
    refine isom_of_bij f ⟨fun p q hpq => ?_, fun v => ?_⟩ (fun p q => ?_)
    · obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
      rw [hf, hf] at hpq
      have h1 : (a - a') • ep = (b' - b) • em := by rw [sub_smul, sub_smul]; linear_combination (norm := module) hpq
      have hp0 := hdisj c0 c1 _ (Ne.symm hne) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hx0))
        (h1 ▸ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hx1))
      have hm0 : (b' - b) • em = 0 := h1 ▸ hp0
      have hep : ep ≠ 0 := fun h0 => by have := congrArg l h0; rw [hlp, map_zero] at this; exact inv_ne_zero hc0' this
      have hem : em ≠ 0 := fun h0 => by have := congrArg l h0; rw [hlm, map_zero] at this; exact inv_ne_zero hc0' this
      have ha := (smul_eq_zero.1 hp0).resolve_right hep
      have hb := (smul_eq_zero.1 hm0).resolve_right hem
      ext
      · exact sub_eq_zero.1 ha
      · exact (sub_eq_zero.1 hb).symm
    · obtain ⟨v0, hv0, v1, hv1, rfl⟩ := Submodule.mem_sup.1 (hall v)
      refine ⟨(l v0 * c0, l v1 * c0), ?_⟩
      rw [hf, hline c0 x0 hx0 hlx0 v0 hv0, hline c1 x1 hx1 hlx1 v1 hv1]
      simp only [ep, em, smul_smul, map_smul, hlx0, hlx1, smul_eq_mul, mul_one]
      rw [mul_assoc, mul_inv_cancel₀ hc0', mul_one, mul_assoc, mul_inv_cancel₀ hc0', mul_one]
    · obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
      rw [S2_apply, hf, hf, hf, hmul]
      simp only [map_add, map_smul, hlp, hlm, hEp, hEm, smul_eq_mul, smul_add, smul_neg, smul_smul]
      match_scalars <;> field_simp <;> ring

end model

section diag

variable [IsAlgClosed K] [FiniteDimensional K V] {δ : K} {μ : Mult K V}

/-- semisimple (diagonalizable) right multiplications act on root subspaces as scalars -/
lemma scalar_of_semisimple (hR : RComm μ) (hss : ∀ y, (R μ y).IsSemisimple) {κ : V → K} {x : V}
    (hx : x ∈ rs μ κ) (y : V) : μ x y = κ y • x := by
  have := (Submodule.mem_iInf _).1 hx y
  rw [(hss y).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at this
  exact Module.End.mem_eigenspace_iff.1 this

/-- Lemma `lem:diag` (with "diagonalizable" in the form: every right multiplication acts on every
root subspace as a scalar; see `scalar_of_semisimple`) -/
theorem lem_diag {h : IsDNov δ μ} (S : KeySet h) (hS : IsSimple μ)
    (hsc : ∀ (κ : Module.Dual K V) x y, x ∈ rsD μ κ → μ x y = κ y • x) :
    Isom μ (mulK K) ∨ (δ = -1 ∧ Isom μ (S2 (K := K))) := by
  have hN : ∀ y, S.N y = 0 := by
    intro y; ext x
    rw [sum_piR h x, map_sum]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    rw [S.N_apply_of_mem hκ (piR_mem h κ x), hsc κ _ y (piR_mem h κ x), sub_self]
  have hmul : ∀ x y, μ x y = S.l y • S.E x := fun x y => by
    rw [S.lem_form_A x y, hN, LinearMap.zero_apply, add_zero]
  have hl : S.l ≠ 0 := fun h0 => by have := S.hz0; rw [h0] at this; simp at this
  refine diag_model S.l S.E h hS hl hmul ?_ ?_
  · rw [eq_top_iff, ← (root_decompD (RComm.of_dnov h)).1]
    refine iSup_le fun κ => ?_
    intro x hx
    exact Submodule.mem_iSup_of_mem (κ S.z0) (Module.End.mem_eigenspace_iff.2 (S.E_apply_of_mem hx))
  · intro c hc hc0
    subst hc0
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    have hEx : S.E x = 0 := by simpa using Module.End.mem_eigenspace_iff.1 hx
    have := congrArg S.Einv hEx
    rw [← Module.End.mul_apply, S.lem_form_C.2.1, Module.End.one_apply, map_zero] at this
    exact h0 this

end diag

section nov

variable [IsAlgClosed K] [FiniteDimensional K V] [CharZero K] {μ : Mult K V}

/-- Lemma `lem:nov` (A): for a Novikov algebra with the only root `λ ≠ 0`, `λ` is multiplicative -/
theorem lem_nov_A (h : IsDNov (1 : K) μ) (l : Module.Dual K V) (hl : rsD μ l = ⊤) (hV : (⊤ : Submodule K V) ≠ ⊥)
    (y z : V) : l (μ y z) = l y * l z := by
  have hR := RComm.of_dnov h
  let N : V → End K V := fun y => R μ y - l y • (1 : End K V)
  have hNnil : ∀ y, IsNilpotent (N y) := fun y =>
    ⟨maxGenEigenspaceIndex (R μ y) (l y), LinearMap.ext fun x => by
      have hx : x ∈ rs μ l := (hl ▸ Submodule.mem_top : x ∈ rsD μ l)
      have := (Submodule.mem_iInf _).1 hx y
      simpa [N] using pow_sub_index_eq_zero (R μ y) (l y) this⟩
  have htr0 : ∀ f : End K V, IsNilpotent f → LinearMap.trace K V f = 0 :=
    fun f hf => (LinearMap.isNilpotent_trace_of_isNilpotent hf).eq_zero
  have hcomm : Commute (N z) (N y) := by
    simp only [N, Commute, SemiconjBy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, hR z y]
    module
  -- `tr R_{yz} = tr (R_z R_y)`
  have hop := (lem_op h 0 y z).2.1
  simp only [one_smul] at hop
  have htr : LinearMap.trace K V (R μ (μ y z)) = LinearMap.trace K V (R μ z * R μ y) := by
    have := congrArg (LinearMap.trace K V) hop
    rw [map_sub, map_sub, LinearMap.trace_mul_comm, sub_self] at this
    exact (sub_eq_zero.1 this.symm)
  have e1 : R μ (μ y z) = N (μ y z) + l (μ y z) • 1 := by simp [N]
  have e2 : R μ z * R μ y = N z * N y + l z • N y + l y • N z + (l y * l z) • 1 := by
    simp only [N, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    module
  rw [e1, e2] at htr
  simp only [map_add, map_smul, htr0 _ (hNnil _), htr0 _ (hcomm.isNilpotent_mul_right (hNnil z)),
    LinearMap.trace_one, smul_eq_mul, mul_zero, zero_add] at htr
  have hn : (finrank K V : K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    intro h0
    haveI := Module.finrank_zero_iff.1 h0
    exact hV (Subsingleton.elim _ _)
  have := mul_right_cancel₀ hn (by linear_combination htr : l (μ y z) * finrank K V = l y * l z * finrank K V)
  exact this

lemma top_ne_bot_of_dual {l : Module.Dual K V} (hl0 : l ≠ 0) : (⊤ : Submodule K V) ≠ ⊥ := by
  intro h0; apply hl0; ext v
  have : v ∈ (⊤ : Submodule K V) := trivial
  rw [h0, Submodule.mem_bot] at this; simp [this]

lemma nov_ker_ideal (h : IsDNov (1 : K) μ) {l : Module.Dual K V} (hl : rsD μ l = ⊤) (hl0 : l ≠ 0) :
    IsIdeal μ (LinearMap.ker l) := by
  intro x y hy
  rw [LinearMap.mem_ker] at hy ⊢
  have hA := lem_nov_A h l hl (top_ne_bot_of_dual hl0)
  exact ⟨by rw [hA, hy, mul_zero], by show l (μ y x) = 0; rw [hA, hy, zero_mul]⟩

/-- Lemma `lem:nov` (B) -/
theorem lem_nov_B (h : IsDNov (1 : K) μ) (l : Module.Dual K V) (hl : rsD μ l = ⊤) (hl0 : l ≠ 0) :
    IsIdeal μ (LinearMap.ker l) ∧
    IsRightNil (subMult μ (LinearMap.ker l) (fun x _ y hy => (nov_ker_ideal h hl hl0 x y hy).1)) ∧
    (∀ J : Submodule K V, IsIdeal μ J → J ≠ ⊤ → J ≤ LinearMap.ker l) ∧
    Isom (quotMult μ (LinearMap.ker l) (nov_ker_ideal h hl hl0)) (mulK K) := by
  have hV := top_ne_bot_of_dual hl0
  have hA := lem_nov_A h l hl hV
  have hR := RComm.of_dnov h
  have hNnil : ∀ y, IsNilpotent (R μ y - l y • (1 : End K V)) := fun y =>
    ⟨maxGenEigenspaceIndex (R μ y) (l y), LinearMap.ext fun x => by
      have hx : x ∈ rs μ l := (hl ▸ Submodule.mem_top : x ∈ rsD μ l)
      have := (Submodule.mem_iInf _).1 hx y
      simpa using pow_sub_index_eq_zero (R μ y) (l y) this⟩
  refine ⟨nov_ker_ideal h hl hl0, ?_, fun J hJ hne => ?_, ?_⟩
  · rw [lem_rnil]
    · intro x
      obtain ⟨k, hk⟩ := hNnil x
      refine ⟨k, LinearMap.ext fun w => Subtype.ext ?_⟩
      have hx0 : l x = 0 := x.2
      have e : ∀ (j : ℕ) (w : LinearMap.ker l), (((R (subMult μ (LinearMap.ker l) (fun x _ y hy => (nov_ker_ideal h hl hl0 x y hy).1)) x) ^ j) w : V) =
          ((R μ x - l x • (1 : End K V)) ^ j) w := by
        intro j
        induction j with
        | zero => intro w; simp
        | succ j ih => intro w; rw [pow_succ', Module.End.mul_apply, R_apply, subMult_coe, ih,
            pow_succ', Module.End.mul_apply]; simp [hx0]
      rw [e, hk]; simp
    · intro y z; ext w
      have := congrArg (fun f : End K V => f w) (hR y z)
      simpa [Module.End.mul_apply] using this
  · intro x hx
    by_contra hlx
    rw [LinearMap.mem_ker] at hlx
    apply hne
    set x' := (l x)⁻¹ • x
    have hx' : x' ∈ J := J.smul_mem _ hx
    have hlx' : l x' = 1 := by simp [x', hlx]
    have hu : IsUnit (R μ x') := by
      have : R μ x' = 1 + (R μ x' - l x' • (1 : End K V)) := by rw [hlx', one_smul]; abel
      rw [this]
      exact (hNnil x').isUnit_add_left_of_commute isUnit_one (Commute.one_right _)
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨u, rfl⟩ := ((Module.End.isUnit_iff _).1 hu).2 v
    exact (hJ u x' hx').1
  · have hsurj : Function.Surjective l := by
      obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by by_contra hc; push Not at hc; exact hl0 (LinearMap.ext hc)
      intro a; exact ⟨(a / l v) • v, by simp [hv]⟩
    let e := l.quotKerEquivOfSurjective hsurj
    refine ⟨⟨e, fun x y => ?_⟩⟩
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    simp only [quotMult_mk, e, LinearMap.quotKerEquivOfSurjective_apply_mk, mulK_apply, hA]

/-- a simple algebra is not right nilpotent -/
lemma not_rightNil_of_simple {μ : Mult K V} (hS : IsSimple μ) : ¬ IsRightNil μ := by
  have h1 : rpow μ 1 = ⊤ := by
    rcases hS.2 (rpow μ 1) (fun x y hy => ⟨Submodule.subset_span ⟨x, trivial, y, rfl⟩,
      Submodule.subset_span ⟨y, trivial, x, rfl⟩⟩) with h0 | h0
    · exfalso; apply hS.1; ext x y
      have : μ x y ∈ rpow μ 1 := Submodule.subset_span ⟨x, trivial, y, rfl⟩
      rw [h0, Submodule.mem_bot] at this; simpa using this
    · exact h0
  have hall : ∀ n, rpow μ n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [rpow, ih]; exact h1
  rintro ⟨k, hk⟩
  apply hS.1; ext x y
  have : x ∈ rpow μ k := (hall k).symm ▸ Submodule.mem_top
  rw [hk, Submodule.mem_bot] at this; simp [this]

/-- Lemma `lem:nov`, last claim: every simple finite-dimensional Novikov algebra is `≅ ℂ` -/
theorem lem_nov_simple (h : IsDNov (1 : K) μ) (hS : IsSimple μ) : Isom μ (mulK K) := by
  have hR := RComm.of_dnov h
  obtain ⟨l, hl, hl0⟩ : ∃ l : Module.Dual K V, rsD μ l ≠ ⊥ ∧ l ≠ 0 := by
    by_contra hc; push Not at hc
    exact not_rightNil_of_simple hS ((cor_roots_D hR).2 fun l hl => hc l hl)
  have hlt : rsD μ l = ⊤ := (hS.2 _ (cor_roots_A h l)).resolve_left hl
  obtain ⟨hkI, -, -, -⟩ := lem_nov_B h l hlt hl0
  have hker : LinearMap.ker l = ⊥ := by
    rcases hS.2 _ hkI with h0 | h0
    · exact h0
    · exact absurd (LinearMap.ker_eq_top.1 h0) hl0
  have hV := top_ne_bot_of_dual hl0
  have hsurj : Function.Surjective l := by
    obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by by_contra hc; push Not at hc; exact hl0 (LinearMap.ext hc)
    intro a; exact ⟨(a / l v) • v, by simp [hv]⟩
  exact ⟨⟨LinearEquiv.ofBijective l (show Function.Bijective l from ⟨LinearMap.ker_eq_bot.1 hker, hsurj⟩),
    fun x y => by
      show l (μ x y) = l x * l y
      exact lem_nov_A h l hlt hV x y⟩⟩

end nov

end DNov
