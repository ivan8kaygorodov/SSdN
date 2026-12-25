import DNov.ThmE

/-!
# §5: Remark `rem:nov`: `K[t]` with `f ∘ g = f g'` is a simple non-commutative Novikov algebra
-/

namespace DNov

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- `f ∘ g = f g'` -/
noncomputable def derMult (K : Type*) [Field K] : Mult K K[X] :=
  LinearMap.mk₂ K (fun f g => f * derivative g)
    (by intro a b c; ring) (by intro r a b; simp [Algebra.smul_def, mul_assoc])
    (by intro a b c; simp [mul_add]) (by intro r a b; simp [Algebra.smul_def]; ring)

@[simp] lemma derMult_apply (f g : K[X]) : derMult K f g = f * derivative g := rfl

lemma derivative_surj (g : K[X]) : ∃ h, derivative h = g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; exact ⟨a + b, by rw [derivative_add, ha, hb]⟩
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [derivative_monomial]
    congr 1
    push_cast
    field_simp

/-- **Remark `rem:nov`.** -/
theorem rem_nov : IsDNov (1 : K) (derMult K) ∧ IsSimple (derMult K) ∧
    derMult K 1 X ≠ derMult K X 1 := by
  have hnc : derMult K 1 X ≠ derMult K X 1 := by simp
  refine ⟨⟨fun x y z => ?_, fun x y z => ?_⟩, ⟨fun h => hnc (by rw [h]; rfl), fun I hI => ?_⟩, hnc⟩
  · simp only [derMult_apply, one_smul, derivative_mul]; ring
  · simp only [derMult_apply]; ring
  by_cases h0 : I = ⊥
  · exact Or.inl h0
  right
  -- `I` is closed under multiplication by polynomials
  have hmul : ∀ f ∈ I, ∀ g, f * g ∈ I := by
    intro f hf g
    obtain ⟨h, rfl⟩ := derivative_surj g
    exact (hI h f hf).2
  have hder : ∀ f ∈ I, derivative f ∈ I := by
    intro f hf; have := (hI 1 f hf).1; simpa using this
  have hex : ∃ n, ∃ f ∈ I, f ≠ 0 ∧ f.natDegree = n := by
    obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    exact ⟨_, f, hf, hne, rfl⟩
  classical
  obtain ⟨f, hf, hne, hdeg⟩ := Nat.find_spec hex
  have hd0 : f.natDegree = 0 := by
    by_contra hd
    have hfd : derivative f ≠ 0 := by
      intro h'; exact hd (natDegree_eq_zero_of_derivative_eq_zero h')
    have hlt := natDegree_derivative_lt hd
    exact Nat.find_min hex (hdeg ▸ hlt) ⟨_, hder f hf, hfd, rfl⟩
  rw [natDegree_eq_zero] at hd0
  obtain ⟨c, rfl⟩ := hd0
  have hc : c ≠ 0 := fun h => hne (by simp [h])
  refine eq_top_iff.2 fun g _ => ?_
  have := hmul _ hf (C c⁻¹ * g)
  rwa [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul] at this

end DNov
