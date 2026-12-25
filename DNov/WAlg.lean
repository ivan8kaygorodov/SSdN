import DNov.Semisimple

/-!
# §4.1: the algebras `𝐖_r(𝐕)`, Lemma `lem:W`
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K : Type*} [Field K] (r : ℕ) (Vs : Submodule K (Fin r → K))

/-- `𝐖_r(𝐕) = K^r ⊕ 𝐕` with `(a,v)(c,w) = ((a+v)·c, 0)` -/
def WAlg : Mult K ((Fin r → K) × Vs) :=
  LinearMap.mk₂ K (fun x y => ((x.1 + (x.2 : Fin r → K)) * y.1, 0))
    (by intros; ext <;> simp [add_mul] <;> ring) (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp [mul_add]) (by intros; ext <;> simp [mul_left_comm])

variable {r Vs}

@[simp] lemma WAlg_apply (x y : (Fin r → K) × Vs) :
    WAlg r Vs x y = ((x.1 + (x.2 : Fin r → K)) * y.1, 0) := rfl

/-- `lem:W` (A): `𝐖_r(𝐕)` is bicommutative -/
theorem lem_W_bicom : IsDNov (0 : K) (WAlg r Vs) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩
  · ext <;> simp [mul_comm, mul_left_comm, mul_assoc]
  · ext <;> simp [mul_comm, mul_left_comm, mul_assoc]

/-- `f_i = (e_i, 0)` -/
def fW (i : Fin r) : (Fin r → K) × Vs := (Pi.single i 1, 0)

@[simp] lemma fW_fst (i : Fin r) : (fW (Vs := Vs) i).1 = Pi.single i 1 := rfl
@[simp] lemma fW_snd (i : Fin r) : (fW (Vs := Vs) i).2 = 0 := rfl

lemma smul_fW (i : Fin r) (c : K) : c • fW (Vs := Vs) i = (c • Pi.single i 1, 0) := by
  ext <;> simp

/-- `lem:W` (A): `𝐖_r(𝐕)` has no nonzero ideals with zero square (hence it is semisimple by
`lem:ss`) -/
theorem lem_W_noZeroSq (I : Submodule K ((Fin r → K) × Vs)) (hI : IsIdeal (WAlg r Vs) I)
    (h0 : prodSp (WAlg r Vs) I I = ⊥) : I = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hfi : ∀ i, (fW (Vs := Vs) i) ∈ I → False := fun i hi => by
    have := mul_mem_prodSp (μ := WAlg r Vs) hi hi
    rw [h0, Submodule.mem_bot] at this
    have := congrArg (fun p => p.1 i) this
    simp at this
  -- `f_i x = λ_i(x) f_i`, `x f_i = ψ_i(x) f_i`
  have hl : ∀ j, x.1 j = 0 := by
    intro j
    by_contra hne
    apply hfi j
    have := I.smul_mem (x.1 j)⁻¹ (hI (fW j) x hx).1
    have e : (x.1 j)⁻¹ • WAlg r Vs (fW j) x = fW j := by
      ext k
      · by_cases hk : k = j
        · subst hk; simp [hne]
        · simp [Pi.single_apply, hk]
      · simp
    rwa [e] at this
  have hv : ∀ j, (x.2 : Fin r → K) j = 0 := by
    intro j
    by_contra hne
    apply hfi j
    have := I.smul_mem ((x.2 : Fin r → K) j)⁻¹ (hI (fW j) x hx).2
    have e : ((x.2 : Fin r → K) j)⁻¹ • WAlg r Vs x (fW j) = fW j := by
      ext k
      · by_cases hk : k = j
        · subst hk; simp [hl, hne]
        · simp [Pi.single_apply, hk]
      · simp
    rwa [e] at this
  rw [Submodule.mem_bot]
  ext j
  · exact hl j
  · exact hv j

/-- `lem:W` (B): the square of `𝐖_r(𝐕)` is `K^r ⊕ 0`; it is all of `𝐖_r(𝐕)` iff `𝐕 = 0` -/
theorem lem_W_sq : prodSp (WAlg r Vs) ⊤ ⊤ = LinearMap.ker (LinearMap.snd K _ _) ∧
    (prodSp (WAlg r Vs) ⊤ ⊤ = ⊤ ↔ Vs = ⊥) := by
  have hsq : prodSp (WAlg r Vs) ⊤ ⊤ = LinearMap.ker (LinearMap.snd K _ _) := by
    refine le_antisymm (prodSp_le fun a _ b _ => by simp) fun x hx => ?_
    rw [LinearMap.mem_ker, LinearMap.snd_apply] at hx
    have : x = ∑ i, x.1 i • WAlg r Vs (fW i) (fW i) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, hx]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mul_mem_prodSp trivial trivial)
  refine ⟨hsq, ?_⟩
  rw [hsq]
  constructor
  · intro ht
    rw [eq_bot_iff]
    intro v hv
    have : ((0 : Fin r → K), (⟨v, hv⟩ : Vs)) ∈ LinearMap.ker (LinearMap.snd K (Fin r → K) Vs) :=
      ht ▸ Submodule.mem_top
    simpa using congrArg Subtype.val this
  · intro hV
    rw [eq_top_iff]
    intro x _
    rw [LinearMap.mem_ker, LinearMap.snd_apply]
    have h2 : (x.2 : Fin r → K) ∈ (⊥ : Submodule K (Fin r → K)) := hV ▸ x.2.2
    exact Subtype.ext (by simpa using h2)

end DNov
