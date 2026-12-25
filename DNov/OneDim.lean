import DNov.BimodN4
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Irreducible modules over finitely many commuting operators (Hilbert's Nullstellensatz)

If `K` is algebraically closed and `M` is a nonzero vector space (of arbitrary dimension) with
finitely many pairwise commuting operators and no invariant subspaces except `0` and `M`, then
`M` is one-dimensional. Proof: `M ≅ A/𝔪` for the generated commutative algebra `A` and a maximal
ideal `𝔪`; `A/𝔪` is a finitely generated field over `K`, hence finite (Zariski's lemma,
`finite_of_finite_type_of_isJacobsonRing`), hence `K`.
-/

namespace DNov

open Module

variable {K M : Type*} [Field K] [IsAlgClosed K] [AddCommGroup M] [Module K M]

theorem irred_comm_one_dim {ι : Type*} [Finite ι] (T : ι → End K M)
    (hc : ∀ i j, T i * T j = T j * T i) (hM : (⊤ : Submodule K M) ≠ ⊥)
    (hirr : ∀ N : Submodule K M, (∀ i, ∀ u ∈ N, T i u ∈ N) → N = ⊥ ∨ N = ⊤) :
    finrank K M = 1 := by
  classical
  let S : Set (End K M) := Set.range T
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hc i j
  let A := Algebra.adjoin K S
  have hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      intro b hb
      induction hb using Algebra.adjoin_induction with
      | mem y hy => exact hS x hx y hy
      | algebraMap c => exact (Algebra.commutes c x).symm
      | add p q _ _ h1 h2 => rw [mul_add, add_mul, h1, h2]
      | mul p q _ _ h1 h2 => rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
    | algebraMap c => intro b _; exact Algebra.commutes c b
    | add p q _ _ h1 h2 => intro b hb; rw [add_mul, mul_add, h1 b hb, h2 b hb]
    | mul p q _ _ h1 h2 => intro b hb; rw [mul_assoc, h2 b hb, ← mul_assoc, h1 b hb, mul_assoc]
  letI : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => Subtype.ext (hcomm a.1 a.2 b.1 b.2) }
  obtain ⟨m, -, hm⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  -- `a ↦ a m`
  let φ : A →ₗ[K] M := (LinearMap.applyₗ m).comp A.val.toLinearMap
  have hφ : ∀ a : A, φ a = (a : End K M) m := fun a => rfl
  -- invariant subspaces under all of `A`
  have hinvA : ∀ N : Submodule K M, (∀ i, ∀ u ∈ N, T i u ∈ N) →
      ∀ a : A, ∀ u ∈ N, (a : End K M) u ∈ N := by
    intro N hN a
    obtain ⟨a, ha⟩ := a
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hN i
    | algebraMap c => intro u hu; simpa [Module.algebraMap_end_apply] using N.smul_mem c hu
    | add a b _ _ h1 h2 => intro u hu; exact N.add_mem (h1 u hu) (h2 u hu)
    | mul a b _ _ h1 h2 => intro u hu; exact h1 _ (h2 u hu)
  have hTA : ∀ i, T i ∈ A := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  -- the range `A m` is invariant, hence everything
  have hsurj : ∀ u : M, ∃ a : A, (a : End K M) m = u := by
    have hinv : ∀ i, ∀ u ∈ LinearMap.range φ, T i u ∈ LinearMap.range φ := by
      rintro i _ ⟨a, rfl⟩
      exact ⟨⟨T i, hTA i⟩ * a, by simp [hφ, mul_apply_eq_comp]⟩
    rcases hirr _ hinv with h0 | h0
    · exfalso; apply hm
      have : φ 1 ∈ LinearMap.range φ := ⟨1, rfl⟩
      rw [h0, Submodule.mem_bot] at this; simpa [hφ] using this
    · intro u; obtain ⟨a, ha⟩ := (h0 ▸ Submodule.mem_top : u ∈ LinearMap.range φ); exact ⟨a, ha⟩
  -- the annihilator ideal is maximal
  let I : Ideal A :=
    { carrier := {a | (a : End K M) m = 0}
      add_mem' := fun {a b} ha hb => by simp_all
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        show ((c * a : A) : End K M) m = 0
        simp [mul_apply_eq_comp, show (a : End K M) m = 0 from ha] }
  have hImax : I.IsMaximal := by
    refine Ideal.isMaximal_iff.2 ⟨fun h1 => hm (by have h2 : ((1 : A) : End K M) m = 0 := h1; simpa using h2), fun J x hIJ hx hxJ => ?_⟩
    -- `J m` is a nonzero invariant subspace
    let N : Submodule K M :=
      { carrier := {u | ∃ j ∈ J, (j : End K M) m = u}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, J.add_mem ha hb, by simp⟩
        zero_mem' := ⟨0, J.zero_mem, by simp⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          exact ⟨algebraMap K A c * a, J.mul_mem_left _ ha, by
            simp [mul_apply_eq_comp, Module.algebraMap_end_apply]⟩ }
    have hN : ∀ i, ∀ u ∈ N, T i u ∈ N := by
      rintro i _ ⟨a, ha, rfl⟩
      exact ⟨⟨T i, hTA i⟩ * a, J.mul_mem_left _ ha, by simp [mul_apply_eq_comp]⟩
    rcases hirr N hN with h0 | h0
    · exfalso; apply hx
      have : (x : End K M) m ∈ N := ⟨x, hxJ, rfl⟩
      rw [h0, Submodule.mem_bot] at this; exact this
    · obtain ⟨j, hj, hjm⟩ := (h0 ▸ Submodule.mem_top : m ∈ N)
      have h1j : 1 - j ∈ I := by show ((1 - j : A) : End K M) m = 0; simp [hjm]
      have := J.add_mem (hIJ h1j) hj
      rwa [sub_add_cancel] at this
  letI := Ideal.Quotient.field I
  -- `A/𝔪` is finite over `K`, hence equal to `K`
  haveI : Algebra.FiniteType K A := by
    rw [← Subalgebra.fg_iff_finiteType]
    have := Subalgebra.fg_adjoin_finset (R := K) (Set.finite_range T).toFinset
    rwa [Set.Finite.coe_toFinset] at this
  haveI : Algebra.FiniteType K (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective K I)
  haveI : Module.Finite K (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := A ⧸ I)
  have hscal : ∀ a : A, ∃ c : K, (a : End K M) m = c • m := by
    intro a
    obtain ⟨c, hc⟩ := hbij.2 (Ideal.Quotient.mk I a)
    refine ⟨c, ?_⟩
    have : algebraMap K A c - a ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc]
      rw [sub_eq_zero]; rfl
    have h2 : ((algebraMap K A c - a : A) : End K M) m = 0 := this
    simp [Module.algebraMap_end_apply, sub_eq_zero] at h2
    exact h2.symm
  have htop : (⊤ : Submodule K M) = K ∙ m := by
    refine (eq_top_iff.2 fun u _ => ?_).symm
    obtain ⟨a, rfl⟩ := hsurj u
    obtain ⟨c, hc⟩ := hscal a
    rw [hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m)
  rw [← finrank_top, htop, finrank_span_singleton hm]

end DNov
