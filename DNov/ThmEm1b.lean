import DNov.ThmEm1a
import DNov.WIso
import DNov.S2

/-!
# §5: Theorem `thm:E`, case `δ = −1`, second part

For a simple anti-Novikov algebra `𝔄` (arbitrary dimension):
* the centroid `Cent μ` is a field (`cent_isField`);
* `R_t = κ(t)J` with `J = R_{z₀}`, `κ : 𝔄 → Cent μ`;
* `Ψ(x) = (κ(Jx), κ(x))` is an injective homomorphism `𝔄 → 𝐍(Cent μ, d)`;
* either `Ψ` is onto (`𝔄 ≅ 𝐍(Cent μ, d)`) or `𝔄` is commutative (and then associative).
-/

set_option linter.unusedSectionVars false

universe u v

namespace DNov

open Module

variable {K : Type u} {V : Type v} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {μ : Mult K V}

/-- the centroid -/
def Cent (μ : Mult K V) : Subalgebra K (End K V) where
  carrier := {T | (∀ x y, T (μ x y) = μ x (T y)) ∧ ∀ x y, T (μ x y) = μ (T x) y}
  mul_mem' := by
    rintro S T ⟨hS1, hS2⟩ ⟨hT1, hT2⟩
    exact ⟨fun x y => by simp only [mul_apply_eq_comp]; rw [hT1, hS1],
      fun x y => by simp only [mul_apply_eq_comp]; rw [hT2, hS2]⟩
  add_mem' := by
    rintro S T ⟨hS1, hS2⟩ ⟨hT1, hT2⟩
    exact ⟨fun x y => by simp [hS1, hT1], fun x y => by simp [hS2, hT2]⟩
  algebraMap_mem' := fun c =>
    ⟨fun x y => by simp [Module.algebraMap_end_apply],
      fun x y => by simp [Module.algebraMap_end_apply]⟩

lemma cent_L (T : Cent μ) (x y : V) : (T : End K V) (μ x y) = μ x ((T : End K V) y) := T.2.1 x y
lemma cent_R (T : Cent μ) (x y : V) : (T : End K V) (μ x y) = μ ((T : End K V) x) y := T.2.2 x y

section simple

variable (h : IsDNov (-1 : K) μ) (hs : IsSimple μ)
include h hs

lemma hS_triv : IsDNovSuper (-1 : K) (Grading.trivial μ) := (isDNovSuper_trivial_iff _ _).2 h

lemma cent_ecent (T : Cent μ) : IsECent (Grading.trivial μ) (T : End K V) := by
  refine ⟨cent_L T, cent_R T, fun i v hv => ?_⟩
  rcases Grading.part_cases i with rfl | rfl
  · simp [Grading.trivial]
  · simp only [Grading.trivial, one_ne_zero, ite_false, Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]

lemma cent_comm (S T : Cent μ) : S * T = T * S := by
  have hsq := sq_top (hS_triv h hs) (simpleSuper_trivial hs)
  apply Subtype.ext
  ext v
  have hv : v ∈ prodSp μ ⊤ ⊤ := by rw [hsq]; trivial
  refine prodSp_ind (p := fun v => ((S * T : Cent μ) : End K V) v = ((T * S : Cent μ) : End K V) v)
    (by simp) ?_ ?_ ?_ hv
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro c x hx; simp only [map_smul, hx]
  · intro a _ b _
    simp only [Subalgebra.coe_mul, mul_apply_eq_comp]
    rw [cent_L T, cent_R S, cent_R S, cent_L T]

omit [CharZero K] in
lemma V_nontriv : ∃ v : V, v ≠ 0 := by
  by_contra hc; push Not at hc
  exact hs.1 (by ext x y; simp [hc x])

lemma cent_isField : IsField (Cent μ) := by
  refine ⟨⟨0, 1, fun h01 => ?_⟩, fun S T => cent_comm h hs S T, fun {T} hT => ?_⟩
  · obtain ⟨v, hv⟩ := V_nontriv h hs
    have := congrArg (fun T : Cent μ => (T : End K V) v) h01
    simp at this; exact hv this.symm
  · have hT' : (T : End K V) ≠ 0 := fun h0 => hT (Subtype.ext h0)
    have hb := ecent_bij (simpleSuper_trivial hs) (cent_ecent h hs T) hT'
    let e := LinearEquiv.ofBijective (T : End K V) hb
    have he : ∀ v, (T : End K V) (e.symm v) = v := fun v => e.apply_symm_apply v
    refine ⟨⟨e.symm.toLinearMap, fun x y => hb.1 ?_, fun x y => hb.1 ?_⟩, Subtype.ext ?_⟩
    · simp only [LinearEquiv.coe_coe]; rw [he, cent_L T, he]
    · simp only [LinearEquiv.coe_coe]; rw [he, cent_R T, he]
    · ext v; simp [he]

end simple

/-- **Theorem `thm:E`**, case `δ = −1`, for algebras: a simple anti-Novikov algebra of arbitrary
dimension is commutative and associative, or isomorphic to `𝐍(𝓕, d)` for a field `𝓕 ⊇ K`
(the centroid) and `0 ≠ d ∈ 𝓕`. -/
theorem anov_simple (h : IsDNov (-1 : K) μ) (hs : IsSimple μ) :
    ((∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z))) ∨
      ∃ (F : Type v) (_ : Field F) (_ : Algebra K F) (d : F), d ≠ 0 ∧ Isom μ (NF (K := K) F d) := by
  have hS := hS_triv h hs
  have hss := simpleSuper_trivial hs
  let _ : Field (Cent μ) := (cent_isField h hs).toField
  have hall : ∀ v : V, v ∈ (Grading.trivial μ).part 0 := fun v => by simp [Grading.trivial]
  obtain ⟨z0, t0, -, -, hT⟩ := exists_even_T hS hss
  have hJ := J_bij hS hss (hall z0) (hall t0) hT
  -- `T_{z₀,t}` in the centroid
  let Tz : V → Cent μ := fun t => ⟨R μ t * R μ z0,
    (T_ecent hS (hall z0) (hall t)).1, (T_ecent hS (hall z0) (hall t)).2.1⟩
  have Tz_apply : ∀ t x, ((Tz t : Cent μ) : End K V) x = μ (μ x z0) t := fun t x => rfl
  let d : Cent μ := Tz z0
  have hd : d ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := V_nontriv h hs
    apply hv; apply hJ.1; apply hJ.1
    have := congrArg (fun T : Cent μ => (T : End K V) v) h0
    simpa [d, Tz_apply] using this
  let κ : V → Cent μ := fun t => d⁻¹ * Tz t
  -- `R_t = κ(t)J`
  have hdd : ∀ x, ((d⁻¹ : Cent μ) : End K V) (μ (μ x z0) z0) = x := by
    intro x
    have : ((d⁻¹ * d : Cent μ) : End K V) x = x := by rw [inv_mul_cancel₀ hd]; rfl
    simpa [d, Tz_apply] using this
  have hRt : ∀ x t, μ x t = ((κ t : Cent μ) : End K V) (μ x z0) := by
    intro x t
    simp only [κ, Subalgebra.coe_mul, mul_apply_eq_comp, Tz_apply]
    rw [h.2 (μ x z0) z0 t, h.2 x z0 t, hdd]
  -- notation: `f ⬝ v = f(v)` for `f ∈ Cent μ`
  have ext' : ∀ S T : Cent μ, (∀ x, (S : End K V) x = (T : End K V) x) → S = T :=
    fun S T hST => Subtype.ext (LinearMap.ext hST)
  have Tz_add : ∀ t t', Tz (t + t') = Tz t + Tz t' := fun t t' => ext' _ _ fun x => by
    simp [Tz_apply]
  have Tz_smul : ∀ (c : K) t, Tz (c • t) = c • Tz t := fun c t => ext' _ _ fun x => by
    simp [Tz_apply]
  have Tz_F : ∀ (f : Cent μ) t, Tz ((f : End K V) t) = f * Tz t := fun f t => ext' _ _ fun x => by
    simp only [Tz_apply, Subalgebra.coe_mul, mul_apply_eq_comp]; rw [cent_L]
  have κ_add : ∀ t t', κ (t + t') = κ t + κ t' := fun t t' => by simp only [κ, Tz_add, mul_add]
  have κ_smul : ∀ (c : K) t, κ (c • t) = c • κ t := fun c t => by
    simp only [κ, Tz_smul, mul_smul_comm]
  have κ_F : ∀ (f : Cent μ) t, κ ((f : End K V) t) = f * κ t := fun f t => by
    simp only [κ, Tz_F]; ring
  have J_F : ∀ (f : Cent μ) x, μ ((f : End K V) x) z0 = (f : End K V) (μ x z0) := fun f x =>
    (cent_R f x z0).symm
  have κ_JJ : ∀ x, κ (μ (μ x z0) z0) = d * κ x := fun x => by rw [← κ_F]; rfl
  let Ψ : V →ₗ[K] Cent μ × Cent μ :=
    { toFun := fun x => (κ (μ x z0), κ x)
      map_add' := fun x y => by simp only [map_add, LinearMap.add_apply, κ_add, Prod.mk_add_mk]
      map_smul' := fun c x => by
        simp only [map_smul, LinearMap.smul_apply, κ_smul, RingHom.id_apply, Prod.smul_mk] }
  have Ψ_apply : ∀ x, Ψ x = (κ (μ x z0), κ x) := fun x => rfl
  have Ψ_F : ∀ (f : Cent μ) x, Ψ ((f : End K V) x) = (f * κ (μ x z0), f * κ x) := fun f x => by
    rw [Ψ_apply, J_F, κ_F, κ_F]
  have Ψ_mul : ∀ x y, Ψ (μ x y) = NF (K := K) (Cent μ) d (Ψ x) (Ψ y) := by
    intro x y
    rw [hRt x y, Ψ_F, κ_JJ, NF_apply, Ψ_apply, Ψ_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  -- injectivity
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot]
    have hI : IsIdeal μ (LinearMap.ker Ψ) := by
      intro x y hy
      rw [LinearMap.mem_ker, Ψ_apply, Prod.mk_eq_zero] at hy
      refine ⟨?_, ?_⟩
      · rw [LinearMap.mem_ker, hRt x y, hy.2]; simp
      · rw [LinearMap.mem_ker, hRt y x, Ψ_F, κ_JJ, hy.1, hy.2]; simp
    rcases hs.2 _ hI with h0 | h0
    · exact h0
    · exfalso; apply hs.1; ext x t
      have : t ∈ LinearMap.ker Ψ := h0 ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, Ψ_apply, Prod.mk_eq_zero] at this
      rw [hRt x t, this.2]; simp
  by_cases hsurj : Function.Surjective Ψ
  · right
    exact ⟨Cent μ, _, inferInstance, d, hd,
      ⟨⟨LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩, fun x y => Ψ_mul x y⟩⟩⟩
  · left
    have hc : ∀ x y, μ x y = μ y x := by
      intro x y
      by_cases hD : κ (μ x z0) * κ y - κ x * κ (μ y z0) = 0
      · apply hinj
        rw [Ψ_mul, Ψ_mul, Ψ_apply, Ψ_apply, NF_apply, NF_apply]
        refine Prod.ext ?_ ?_ <;> dsimp only
        · ring
        · linear_combination hD
      · exfalso; apply hsurj
        rintro ⟨p, q⟩
        set D := κ (μ x z0) * κ y - κ x * κ (μ y z0)
        let l : Cent μ := (p * κ y - q * κ (μ y z0)) / D
        let n : Cent μ := (κ (μ x z0) * q - κ x * p) / D
        refine ⟨(l : End K V) x + (n : End K V) y, ?_⟩
        rw [map_add, Ψ_F, Ψ_F, Prod.mk_add_mk]
        refine Prod.ext ?_ ?_ <;> dsimp only [l, n]
        · field_simp; ring
        · field_simp; ring
    exact ⟨hc, rem_apl_A' h hc⟩

end DNov
