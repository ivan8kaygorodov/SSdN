import DNov.BimodW3

/-!
# §6.2: the bimodules `𝓜_i`, `𝓜^ℓ_μ`, `𝓜^r_ν` over `𝐖_r(𝐕)`

* `isBimod0_of_bm`: (eq:bm) for a bicommutative algebra gives a bimodule;
* `famI_bimod`, `famL_bimod`, `famR_bimod`: the three families are bimodules (on `𝓜 = K`);
* `fam_distinct`: they are pairwise different.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K : Type*} [Field K]

/-- the converse of `bimod_bm` -/
lemma isBimod0_of_bm {A M : Type*} [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]
    {μ : Mult K A} {ℓ r : A →ₗ[K] End K M} (hA : IsDNov (0 : K) μ)
    (b1 : ∀ x y, r x * r y = r y * r x) (b2 : ∀ x y, ℓ x * ℓ y = ℓ y * ℓ x)
    (b3 : ∀ x y, ℓ (μ x y) = r y * ℓ x) (b4 : ∀ x y, r (μ x y) = ℓ x * r y) :
    IsBimod (0 : K) μ ℓ r := by
  have e1 := fun x y u => congrArg (fun f : End K M => f u) (b1 x y)
  have e2 := fun x y u => congrArg (fun f : End K M => f u) (b2 x y)
  have e3 := fun x y u => congrArg (fun f : End K M => f u) (b3 x y)
  have e4 := fun x y u => congrArg (fun f : End K M => f u) (b4 x y)
  simp only [mul_apply_eq_comp] at e1 e2 e3 e4
  refine ⟨fun p q s => ?_, fun p q s => ?_⟩
  · obtain ⟨x, u⟩ := p; obtain ⟨y, v⟩ := q; obtain ⟨z, w⟩ := s
    ext
    · simpa using hA.1 x y z
    · simp only [splitExt_apply, zero_smul, zero_sub, Prod.snd_sub, Prod.snd_neg, map_add,
        LinearMap.add_apply, Prod.smul_snd, Prod.snd_zero, Prod.fst_sub, Prod.smul_fst]
      linear_combination (norm := module) -(e2 x y w) + e4 x z v - e4 y z u
  · obtain ⟨x, u⟩ := p; obtain ⟨y, v⟩ := q; obtain ⟨z, w⟩ := s
    ext
    · simpa using hA.2 x y z
    · simp only [splitExt_apply, map_add, LinearMap.add_apply]
      linear_combination (norm := module) e3 x y w - e3 x z v + e1 z y u

variable {n : ℕ} {Vs : Submodule K (Fin n → K)}

/-- a one-dimensional bimodule `K` given by two functionals -/
def scal (φ : ((Fin n → K) × Vs) →ₗ[K] K) : ((Fin n → K) × Vs) →ₗ[K] End K K :=
  (LinearMap.smulRight (LinearMap.id) (1 : End K K)).comp φ

@[simp] lemma scal_apply (φ : ((Fin n → K) × Vs) →ₗ[K] K) (x) : scal φ x = φ x • 1 := rfl

lemma scal_bimod {φ χ : ((Fin n → K) × Vs) →ₗ[K] K}
    (h1 : ∀ x y, φ (WAlg n Vs x y) = χ y * φ x) (h2 : ∀ x y, χ (WAlg n Vs x y) = φ x * χ y) :
    IsBimod (0 : K) (WAlg n Vs) (scal φ) (scal χ) := by
  refine isBimod0_of_bm lem_W_bicom (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) (fun x y => ?_)
  all_goals ext; simp only [scal_apply, h1, h2]; simp [mul_comm]

/-- `λ_i` and `ψ_i` -/
def lamW (i : Fin n) : ((Fin n → K) × Vs) →ₗ[K] K := (LinearMap.proj i).comp (LinearMap.fst K _ _)
def psiW (i : Fin n) : ((Fin n → K) × Vs) →ₗ[K] K :=
  lamW i + (LinearMap.proj i).comp (Vs.subtype.comp (LinearMap.snd K _ _))
/-- `π` -/
def piW : ((Fin n → K) × Vs) →ₗ[K] Vs := LinearMap.snd K _ _

@[simp] lemma lamW_apply (i : Fin n) (x : (Fin n → K) × Vs) : lamW i x = x.1 i := rfl
@[simp] lemma psiW_apply (i : Fin n) (x : (Fin n → K) × Vs) :
    psiW i x = x.1 i + (x.2 : Fin n → K) i := rfl

/-- `𝓜_i` is a bimodule -/
theorem famI_bimod (i : Fin n) : IsBimod (0 : K) (WAlg n Vs) (scal (psiW i)) (scal (lamW i)) :=
  scal_bimod (fun x y => by simp; ring) (fun x y => by simp)
/-- `𝓜^ℓ_μ` is a bimodule -/
theorem famL_bimod (μ : Vs →ₗ[K] K) :
    IsBimod (0 : K) (WAlg n Vs) (scal (μ.comp piW)) (scal 0) :=
  scal_bimod (fun x y => by simp [piW]) (fun x y => by simp)
/-- `𝓜^r_ν` is a bimodule -/
theorem famR_bimod (ν : Vs →ₗ[K] K) :
    IsBimod (0 : K) (WAlg n Vs) (scal 0) (scal (ν.comp piW)) :=
  scal_bimod (fun x y => by simp) (fun x y => by simp [piW])

/-- the three families are pairwise different (as pairs `(ℓ, r)` of functionals, which is
isomorphism for one-dimensional bimodules) -/
theorem fam_distinct :
    (∀ i j : Fin n, i ≠ j → lamW (Vs := Vs) i ≠ lamW j) ∧
    (∀ (i : Fin n) (μ : Vs →ₗ[K] K), lamW (Vs := Vs) i ≠ 0) ∧
    (∀ (i : Fin n) (ν : Vs →ₗ[K] K), lamW (Vs := Vs) i ≠ ν.comp piW) ∧
    (∀ (μ ν : Vs →ₗ[K] K), ν ≠ 0 → ((0 : ((Fin n → K) × Vs) →ₗ[K] K) ≠ ν.comp piW)) := by
  refine ⟨fun i j hij h => ?_, fun i μ h => ?_, fun i ν h => ?_, fun μ ν hν h => ?_⟩
  · have := LinearMap.congr_fun h (fW i); simp [Pi.single_apply, hij] at this
  · have := LinearMap.congr_fun h (fW i); simp at this
  · have := LinearMap.congr_fun h (fW i); simp [piW] at this
  · apply hν; ext v
    have := LinearMap.congr_fun h (0, v); simpa [piW] using this.symm

end DNov
