import DNov.ThmDOne

/-!
# §4: Remarks `rem:solv` and `rem:left` — the two-dimensional examples
`v = (1,0)`, `w = (0,1)` in `K × K`.
-/

namespace DNov

variable {K : Type*} [Field K]

/-- the algebra with the only nonzero product `wv = w` -/
def EwV : Mult K (K × K) :=
  LinearMap.mk₂ K (fun x y => (0, x.2 * y.1)) (by intros; ext <;> simp [add_mul])
    (by intros; ext <;> simp [mul_assoc]) (by intros; ext <;> simp [mul_add])
    (by intros; ext <;> simp; ring)

/-- the algebra with the only nonzero product `vw = w` -/
def EvW : Mult K (K × K) :=
  LinearMap.mk₂ K (fun x y => (0, x.1 * y.2)) (by intros; ext <;> simp [add_mul])
    (by intros; ext <;> simp [mul_assoc]) (by intros; ext <;> simp [mul_add])
    (by intros; ext <;> simp; ring)

@[simp] lemma EwV_apply (x y : K × K) : EwV x y = (0, x.2 * y.1) := rfl
@[simp] lemma EvW_apply (x y : K × K) : EvW x y = (0, x.1 * y.2) := rfl

/-- `rem:solv`: `wv = w` is bicommutative (`δ = 0`) -/
lemma EwV_dnov : IsDNov (0 : K) EwV := by
  constructor <;> intros <;> ext <;> simp <;> ring

lemma EwV_sq_le (z : K × K) (hz : z ∈ prodSp EwV ⊤ ⊤) : z.1 = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨a, -, b, -, rfl⟩ := hz; simp
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul c _ _ h => simp [h]

/-- `rem:solv`: `wv = w` is solvable -/
lemma EwV_solvable : IsSolvableI (EwV (K := K)) ⊤ := by
  refine ⟨2, eq_bot_iff.2 fun z hz => ?_⟩
  change z ∈ prodSp EwV (prodSp EwV ⊤ ⊤) (prodSp EwV ⊤ ⊤) at hz
  rw [Submodule.mem_bot]
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, -, b, hb, rfl⟩ := hz
    simp [EwV_sq_le b hb]
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul c _ _ h => simp [h]

/-- `rem:solv`: `wv = w` is not right nilpotent (`w = w v ∈ 𝔄^{<n>}` for all `n`) -/
lemma EwV_not_rightNil : ¬ IsRightNil (EwV (K := K)) := by
  rintro ⟨n, hn⟩
  have : ∀ m, ((0 : K), (1 : K)) ∈ rpow (EwV (K := K)) m := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih => exact Submodule.subset_span ⟨_, ih, (1, 0), by simp⟩
  have h := this n
  rw [hn, Submodule.mem_bot] at h
  simpa using congrArg Prod.snd h

/-- `rem:left`: `vw = w` is `δ`-Novikov for every `δ` -/
lemma EvW_dnov (δ : K) : IsDNov δ EvW := by
  constructor <;> intros <;> ext <;> simp; ring

/-- `rem:left`: `vw = w` is right nilpotent (`𝔄^{<3>} = 0`) -/
lemma EvW_rightNil : IsRightNil (EvW (K := K)) := by
  have h1 : ∀ z ∈ rpow (EvW (K := K)) 1, z.1 = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨a, -, b, rfl⟩ := hz; simp
    | zero => rfl
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul c _ _ h => simp [h]
  refine ⟨2, eq_bot_iff.2 fun z hz => ?_⟩
  rw [Submodule.mem_bot]
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨a, ha, b, rfl⟩ := hz; simp [h1 a ha]
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul c _ _ h => simp [h]

/-- left powers `𝔄^{[1]} = 𝔄`, `𝔄^{[i+1]} = 𝔄 𝔄^{[i]}` -/
def lpow {V : Type*} [AddCommGroup V] [Module K V] (μ : Mult K V) : ℕ → Submodule K V
  | 0 => ⊤
  | n + 1 => Submodule.span K {z | ∃ x, ∃ u ∈ lpow μ n, z = μ x u}

/-- `rem:left`: `vw = w` is not left nilpotent (`v(v(⋯(vw)⋯)) = w`) -/
lemma EvW_not_leftNil (n : ℕ) : lpow (EvW (K := K)) n ≠ ⊥ := by
  intro hn
  have : ∀ m, ((0 : K), (1 : K)) ∈ lpow (EvW (K := K)) m := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih => exact Submodule.subset_span ⟨(1, 0), _, ih, by simp⟩
  have h := this n
  rw [hn, Submodule.mem_bot] at h
  simpa using congrArg Prod.snd h

section general

variable {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V}

/-- `rem:solv`: a right nilpotent subalgebra is solvable -/
lemma solvable_of_rightNil {I : Submodule K V} (hI : IsIdeal μ I) (h : IsRightNilI μ I) :
    IsSolvableI μ I := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, eq_bot_iff.2 (hn ▸ dser_le_rpowI hI n)⟩

lemma dser_top_le_lpow : ∀ n, dser μ ⊤ n ≤ lpow μ n
  | 0 => le_rfl
  | n + 1 => Submodule.span_le.2 fun _ ⟨a, _, b, hb, e⟩ =>
      Submodule.subset_span ⟨a, b, dser_top_le_lpow n hb, e⟩

/-- `rem:left`: `𝔄^{(i)} ⊆ 𝔄^{[i]}`, so a left nilpotent algebra is solvable -/
lemma solvable_of_leftNil (h : ∃ n, lpow μ n = ⊥) : IsSolvableI μ ⊤ := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, eq_bot_iff.2 (hn ▸ dser_top_le_lpow n)⟩

end general

end DNov
