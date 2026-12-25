import DNov.BridgeSuper
import S2.Pow

/-!
# Corollary `cor:pionevar` for the one-variable polynomial `f` itself

The paper passes from `f` to its full linearization `f̃` ([ks26, Proposition 21]). We argue
directly instead, which avoids the linearization:

* `S2Paper.iota (S2Paper.E f) = P₁ + P₂` is the polynomial attached to `f` in [ks26], where
  `(P₁, P₂)` are the coordinates of `f(X₀, X₁, …)` in `𝐍(R,1)`, `X_k = (a_k, b_k)`, `R = ℂ[a,b]`;
* the automorphism `b_k ↦ −b_k` gives `P₁(a,−b) = P₁`, `P₂(a,−b) = −P₂`, so `b₀^{2ν} ∣ P₁ + P₂`
  implies `b₀^{2ν} ∣ P₁` and `b₀^{2ν} ∣ P₂`;
* `t ↦ s²`, `(x₁, x₂) ↦ (x₁, s x₂)` embeds `𝐍(ℂ[t]/(t^ν), t)` into `𝐍(ℂ[s]/(s^{2ν}), 1)`, where the
  value of `f` is obtained from `(P₁, P₂)` by the substitution `a_k ↦ x₁`, `b_k ↦ s x₂`; since
  `s^{2ν} = 0`, it vanishes.

Hence `f` is an identity of `𝔑_ν`, and Corollary `cor:pionevar` follows from `cor:pichain`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Polynomial

/-- values commute with multiplicative linear maps -/
lemma eval_hom {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {μ : Mult ℂ V} {μ' : Mult ℂ W} (T : V →ₗ[ℂ] W) (hT : ∀ x y, T (μ x y) = μ' (T x) (T y))
    (X : ℕ → V) : ∀ w : Tr, T (Tr.eval μ X w) = Tr.eval μ' (fun k => T (X k)) w
  | leaf _ => rfl
  | node u v => by rw [Tr.eval, Tr.eval, hT, eval_hom T hT X u, eval_hom T hT X v]

lemma evalP_hom {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {μ : Mult ℂ V} {μ' : Mult ℂ W} (T : V →ₗ[ℂ] W) (hT : ∀ x y, T (μ x y) = μ' (T x) (T y))
    (X : ℕ → V) (f : Tr →₀ ℂ) : T (evalP μ X f) = evalP μ' (fun k => T (X k)) f := by
  simp only [evalP, map_sum, map_smul, eval_hom T hT X]

/-- `Prod.map ρ ρ` for an algebra homomorphism `ρ` -/
noncomputable def pmap {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (ρ : A →ₐ[ℂ] B) : A × A →ₗ[ℂ] B × B :=
  LinearMap.prodMap ρ.toLinearMap ρ.toLinearMap

lemma pmap_mul {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (ρ : A →ₐ[ℂ] B) (c : A) (x y : A × A) :
    pmap ρ (NF (K := ℂ) A c x y) = NF (K := ℂ) B (ρ c) (pmap ρ x) (pmap ρ y) := by
  ext <;> simp [pmap]

/-- the generic point `X_k = (a_k, b_k)` -/
noncomputable def Xgen (k : ℕ) : S2Paper.R × S2Paper.R := (S2Paper.av k, S2Paper.bv k)

/-- the coordinates `(P₁, P₂)` of `f(X₀, X₁, …)` in `𝐍(R, 1)` -/
noncomputable def genV (f : Tr →₀ ℂ) : S2Paper.R × S2Paper.R := evalP (NF (K := ℂ) S2Paper.R 1) Xgen f

lemma nL_eq (A : Type*) [CommRing A] [Algebra ℂ A] (c : A) : S2Paper.nL A c = NF (K := ℂ) A c := rfl

/-- `ιE(f) = P₁ + P₂` -/
lemma iotaE_eq (f : Tr →₀ ℂ) :
    S2Paper.iota (S2Paper.E (psiB f)) = (genV f).1 + (genV f).2 := by
  have h := bil_ev (S2Paper.nL S2Paper.R 1) S2Paper.Xg f
  rw [nL_eq] at h
  have hX : (fun k => S2Paper.BilAlg.toM (NF (K := ℂ) S2Paper.R 1) (S2Paper.Xg k)) = Xgen := by
    funext k; rfl
  rw [hX] at h
  show (S2Paper.cN (S2Paper.E (psiB f))).1 + (S2Paper.cN (S2Paper.E (psiB f))).2 = _
  have : S2Paper.cN (S2Paper.E (psiB f)) = genV f := h
  rw [this]

/-- `b_k ↦ −b_k` -/
noncomputable def sgnB : S2Paper.R →ₐ[ℂ] S2Paper.R :=
  MvPolynomial.aeval (Sum.elim (fun k => S2Paper.av k) (fun k => -S2Paper.bv k))

/-- `(z₁, z₂) ↦ (σ z₁, −σ z₂)` -/
noncomputable def sgnN : S2Paper.R × S2Paper.R →ₗ[ℂ] S2Paper.R × S2Paper.R :=
  LinearMap.prodMap sgnB.toLinearMap (-sgnB.toLinearMap)

lemma sgnN_mul (x y : S2Paper.R × S2Paper.R) :
    sgnN (NF (K := ℂ) S2Paper.R 1 x y) = NF (K := ℂ) S2Paper.R 1 (sgnN x) (sgnN y) := by
  ext <;> simp [sgnN]

lemma sgnN_gen (f : Tr →₀ ℂ) : sgnN (genV f) = genV f := by
  rw [genV, evalP_hom sgnN sgnN_mul]
  congr 1; funext k
  simp [sgnN, Xgen, sgnB, S2Paper.av, S2Paper.bv]

lemma dvd_parts {ν : ℕ} (f : Tr →₀ ℂ) (h : S2Paper.bv 0 ^ (2 * ν) ∣ (genV f).1 + (genV f).2) :
    S2Paper.bv 0 ^ (2 * ν) ∣ (genV f).1 ∧ S2Paper.bv 0 ^ (2 * ν) ∣ (genV f).2 := by
  have hs := congrArg Prod.fst (sgnN_gen f)
  have hs2 := congrArg Prod.snd (sgnN_gen f)
  simp only [sgnN, LinearMap.prodMap_apply, AlgHom.toLinearMap_apply, LinearMap.neg_apply] at hs hs2
  have hb : sgnB (S2Paper.bv 0 ^ (2 * ν)) = S2Paper.bv 0 ^ (2 * ν) := by
    rw [map_pow, pow_mul, pow_mul]; simp [sgnB, S2Paper.bv]
  have h' := map_dvd sgnB h
  rw [hb, map_add, hs, ← neg_neg (sgnB (genV f).2), hs2] at h'
  have hu : IsUnit (2 : S2Paper.R) := by
    have := (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : ℂ) ≠ 0)).map (algebraMap ℂ S2Paper.R)
    rwa [map_ofNat] at this
  constructor
  · have := dvd_add h h'
    rw [show (genV f).1 + (genV f).2 + ((genV f).1 + -(genV f).2) = 2 * (genV f).1 by ring] at this
    exact (hu.dvd_mul_left).1 this
  · have := dvd_sub h h'
    rw [show (genV f).1 + (genV f).2 - ((genV f).1 + -(genV f).2) = 2 * (genV f).2 by ring] at this
    exact (hu.dvd_mul_left).1 this

/-! ### The embedding `𝐍(ℂ[t]/(t^ν), t) → 𝐍(ℂ[s]/(s^{2ν}), 1)` -/

/-- `t ↦ s²` -/
noncomputable def iotaT (ν : ℕ) : Tnu ℂ ν →ₐ[ℂ] Tnu ℂ (2 * ν) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp (expand ℂ 2)) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    show Ideal.Quotient.mk _ (expand ℂ 2 (X ^ ν * q)) = 0
    rw [map_mul, map_pow, expand_X, ← pow_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by rw [mul_comm]; rfl)))

/-- the class of `s` -/
noncomputable abbrev sT (ν : ℕ) : Tnu ℂ (2 * ν) := Ideal.Quotient.mk _ X

lemma iotaT_mk (ν : ℕ) (p : ℂ[X]) :
    iotaT ν (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (expand ℂ 2 p) := rfl

lemma iotaT_t (ν : ℕ) : iotaT ν (Ideal.Quotient.mk _ X) = sT ν ^ 2 := by
  rw [iotaT_mk, expand_X, map_pow]

lemma sT_iotaT_eq_zero {ν : ℕ} {y : Tnu ℂ ν} (h : sT ν * iotaT ν y = 0) : y = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [iotaT_mk, sT, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro k hk
  have := h (2 * k + 1) (by omega)
  rwa [coeff_X_mul, mul_comm, coeff_expand_mul (by norm_num)] at this

/-- `θ(x₁, x₂) = (ι x₁, s ι x₂)` -/
noncomputable def thetaN (ν : ℕ) : Tnu ℂ ν × Tnu ℂ ν →ₗ[ℂ] Tnu ℂ (2 * ν) × Tnu ℂ (2 * ν) :=
  LinearMap.prodMap (iotaT ν).toLinearMap (LinearMap.mulLeft ℂ (sT ν) ∘ₗ (iotaT ν).toLinearMap)

lemma thetaN_mul (ν : ℕ) (x y : Tnu ℂ ν × Tnu ℂ ν) :
    thetaN ν (Nnu ℂ ν x y) = NF (K := ℂ) (Tnu ℂ (2 * ν)) 1 (thetaN ν x) (thetaN ν y) := by
  ext <;> simp [thetaN, iotaT_t] <;> ring

lemma thetaN_inj {ν : ℕ} {x : Tnu ℂ ν × Tnu ℂ ν} (h : thetaN ν x = 0) : x = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [thetaN] at h1 h2
  refine Prod.ext ?_ (sT_iotaT_eq_zero h2)
  exact sT_iotaT_eq_zero (by rw [h1, mul_zero])

/-- if `b₀^{2ν} ∣ ιE(f)`, then `f` is an identity of `𝔑_ν` -/
theorem ident_Nnu_of_dvd {ν : ℕ} (f : Tr →₀ ℂ)
    (h : S2Paper.bv 0 ^ (2 * ν) ∣ S2Paper.iota (S2Paper.E (psiB f))) : IsIdent (Nnu ℂ ν) f := by
  rw [iotaE_eq] at h
  obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := dvd_parts f h
  intro X
  apply thetaN_inj
  rw [evalP_hom (thetaN ν) (thetaN_mul ν)]
  set ρ : S2Paper.R →ₐ[ℂ] Tnu ℂ (2 * ν) := MvPolynomial.aeval
    (Sum.elim (fun k => iotaT ν (X k).1) (fun k => sT ν * iotaT ν (X k).2))
  have hX : (fun k => thetaN ν (X k)) = fun k => pmap ρ (Xgen k) := by
    funext k; simp [thetaN, pmap, ρ, Xgen, S2Paper.av, S2Paper.bv]
  have hρ1 : ρ 1 = 1 := map_one ρ
  rw [hX, ← hρ1, ← evalP_hom (pmap ρ) (pmap_mul ρ 1)]
  have hb : ρ (S2Paper.bv 0 ^ (2 * ν)) = 0 := by
    have hs : sT ν ^ (2 * ν) = 0 := by
      rw [sT, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
    rw [map_pow, show ρ (S2Paper.bv 0) = sT ν * iotaT ν (X 0).2 by simp [ρ, S2Paper.bv], mul_pow,
      hs, zero_mul]
  show pmap ρ (genV f) = 0
  ext
  · show ρ (genV f).1 = 0; rw [hq1, map_mul, hb, zero_mul]
  · show ρ (genV f).2 = 0; rw [hq2, map_mul, hb, zero_mul]

/-- **Corollary `cor:pionevar`** for the one-variable polynomial `f` itself: let `ιE(f)` be the
polynomial attached to `f` in [ks26] (equal to `b(a+b)p(a,b)` by `S2Paper.onevar_p`). If
`b^{2ν} ∣ ιE(f)`, then `𝔑_ν ⊆ 𝔚` (the subvariety of `𝔄𝔑` defined by `f = 0`), `𝔚` does not satisfy
`[x,y]^s = 0` for `s < 2ν`, and `c_N(𝔚) ≥ ∑_{i=1}^{2ν−1} C(N,i)` for `N ≥ 2ν` -/
theorem cor_pionevar_f (ν : ℕ) [Fact (1 ≤ ν)] (f : Tr →₀ ℂ)
    (hdiv : S2Paper.bv 0 ^ (2 * ν) ∣ S2Paper.iota (S2Paper.E (psiB f))) :
    (∀ g : Tr →₀ ℂ, Cons {anovP, rcP, f} g → IsIdent (Nnu ℂ ν) g) ∧
    (∀ s : ℕ, s + 1 < 2 * ν → ¬ Cons {anovP, rcP, f} (cpow s)) ∧
    (∀ N : ℕ, 2 * ν ≤ N → ∑ i ∈ Finset.Ico 1 (2 * ν), N.choose i ≤ codimV {anovP, rcP, f} N) := by
  have hgen : ∀ s ∈ ({anovP, rcP, f} : Set (Tr →₀ ℂ)), IsIdent (Nnu ℂ ν) s := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · exact anovP_ident (lem_NF_A _)
    · exact rcP_ident (lem_NF_A _)
    · exact ident_Nnu_of_dvd s hdiv
  refine ⟨fun g hg => cons_sound _ hgen hg, fun s hs hc => ?_, fun N hN => ?_⟩
  · have := (commPow_iff _ s).2 (cons_sound _ hgen hc)
    rw [cor_pichain_comm] at this; omega
  · rw [← cor_pichain_codim (K := ℂ) ν hN]
    exact codimN_le_codimV _ hgen N

/-- the form of the paper: `ιE(f) = b(a+b)p(a,b)` and `b^{2ν} ∣ b(a+b)p(a,b)` -/
theorem cor_pionevar_paper (ν : ℕ) [Fact (1 ≤ ν)] (f : Tr →₀ ℂ) {p : S2Paper.R}
    (hp : S2Paper.iota (S2Paper.E (psiB f)) = S2Paper.bv 0 * S2Paper.Cv 0 * p)
    (hdiv : S2Paper.bv 0 ^ (2 * ν) ∣ S2Paper.bv 0 * S2Paper.Cv 0 * p) :
    (∀ g : Tr →₀ ℂ, Cons {anovP, rcP, f} g → IsIdent (Nnu ℂ ν) g) ∧
    (∀ s : ℕ, s + 1 < 2 * ν → ¬ Cons {anovP, rcP, f} (cpow s)) ∧
    (∀ N : ℕ, 2 * ν ≤ N → ∑ i ∈ Finset.Ico 1 (2 * ν), N.choose i ≤ codimV {anovP, rcP, f} N) :=
  cor_pionevar_f ν f (hp ▸ hdiv)

end DNov
