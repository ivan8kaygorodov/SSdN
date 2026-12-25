import DNov.PI3

/-!
# §7: Proposition `prop:piNF` (A) with `ν`, (B), and the identity (eq:L2nu) of (C)
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical

universe u

variable {K : Type u} {F : Type*} [Field K] [CommRing F] [Algebra K F]

/-- `f` is an identity of `(V, μ)` -/
def IsIdent {V : Type*} [AddCommGroup V] [Module K V] (μ : Mult K V) (f : Tr →₀ K) : Prop :=
  ∀ X, evalP μ X f = 0

/-- **`prop:piNF` (A)** with the nilpotency index `ν` of `d` (`d^ν = 0`, `d^e ≠ 0` for `e < ν`):
`f` is an identity iff `C_T(f) = 0` whenever `n − |T| < 2ν` -/
theorem prop_piNF_A_nu [Nontrivial F] {n : ℕ} {f : Tr →₀ K} (hf : IsML n f) {d : F} {ν : ℕ}
    (hν : d ^ ν = 0) (hmin : ∀ e < ν, d ^ e ≠ 0) :
    IsIdent (NF (K := K) F d) f ↔ ∀ T ⊆ Finset.range n, n - T.card < 2 * ν → CT f T = 0 := by
  have key : ∀ e : ℕ, d ^ e ≠ 0 ↔ e < ν := fun e => by
    constructor
    · intro h; by_contra hc; push Not at hc
      exact h (by rw [← Nat.add_sub_cancel' hc, pow_add, hν, zero_mul])
    · exact hmin e
  rw [IsIdent, prop_piNF_A hf]
  refine forall_congr' fun T => forall_congr' fun _ => ?_
  rw [key]; constructor <;> intro h h' <;> exact h (by omega)

/-- **`prop:piNF` (A)**, non-nilpotent `d`: `f` is an identity iff all `C_T(f)` vanish -/
theorem prop_piNF_A_nonnil [Nontrivial F] {n : ℕ} {f : Tr →₀ K} (hf : IsML n f) {d : F}
    (hd : ∀ e : ℕ, d ^ e ≠ 0) :
    IsIdent (NF (K := K) F d) f ↔ ∀ T ⊆ Finset.range n, CT f T = 0 := by
  rw [IsIdent, prop_piNF_A hf]
  exact forall_congr' fun T => forall_congr' fun _ => ⟨fun h => h (hd _), fun h _ => h⟩

/-- values of monomials and polynomials commute with isomorphisms -/
lemma eval_iso {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {μ : Mult K V} {ν : Mult K W} (Φ : MIso μ ν) (X : ℕ → V) :
    ∀ w : Tr, Φ.e (eval μ X w) = eval ν (fun k => Φ.e (X k)) w
  | Tr.leaf k => rfl
  | Tr.node u v => by rw [eval, eval, Φ.map_mul, eval_iso Φ X u, eval_iso Φ X v]

lemma ident_iso {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {μ : Mult K V} {ν : Mult K W} (Φ : MIso μ ν) (f : Tr →₀ K) :
    IsIdent μ f ↔ IsIdent ν f := by
  constructor
  · intro h X
    have := congrArg Φ.e (h fun k => Φ.e.symm (X k))
    simp only [evalP, map_sum, map_smul, eval_iso Φ, LinearEquiv.apply_symm_apply, map_zero] at this
    exact this
  · intro h X
    have := h fun k => Φ.e (X k)
    simp only [evalP, ← eval_iso Φ, ← map_smul, ← map_sum] at this
    exact Φ.e.injective (by rw [evalP, this, map_zero])

/-- **`prop:piNF` (B)**: for non-nilpotent `d` (e.g. `𝓕` a field and `d ≠ 0`), `𝐍(𝓕, d)` and `𝐒₂`
have the same multilinear identities -/
theorem prop_piNF_B [CharZero K] [Nontrivial F] {d : F} (hd : ∀ e : ℕ, d ^ e ≠ 0) {n : ℕ}
    {f : Tr →₀ K} (hf : IsML n f) : IsIdent (NF (K := K) F d) f ↔ IsIdent (S2 (K := K)) f := by
  rw [ident_iso S2iso, prop_piNF_A_nonnil hf hd, prop_piNF_A_nonnil (F := K) hf
    (fun e => by simp)]

/-- **`prop:piNF` (B)**, the variety: assuming the cited result of [ks26, Theorem 6] that every
multilinear identity of `𝐒₂` holds in all anti-Novikov algebras, `𝐍(𝓕, d)` (non-nilpotent `d`)
satisfies exactly the multilinear identities of the variety of anti-Novikov algebras -/
theorem prop_piNF_B_variety [CharZero K] [Nontrivial F] {d : F} (hd : ∀ e : ℕ, d ^ e ≠ 0)
    (ks6 : ∀ (n : ℕ) (f : Tr →₀ K), IsML n f → IsIdent (S2 (K := K)) f →
      ∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : Mult K V), IsDNov (-1 : K) μ → IsIdent μ f)
    {n : ℕ} {f : Tr →₀ K} (hf : IsML n f) :
    IsIdent (NF (K := K) F d) f ↔
      ∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : Mult K V), IsDNov (-1 : K) μ → IsIdent μ f := by
  constructor
  · intro h; exact ks6 n f hf ((prop_piNF_B hd hf).1 h)
  · intro h
    rw [prop_piNF_B hd hf]
    exact h (K × K) S2 (by
      refine ⟨fun x y z => ?_, fun x y z => ?_⟩ <;> ext <;> simp [S2] <;> ring)

/-- the left-normed monomial `(⋯((x_0 x_1) x_2)⋯) x_m` -/
def lnorm : ℕ → Tr
  | 0 => Tr.leaf 0
  | m + 1 => Tr.node (lnorm m) (Tr.leaf (m + 1))

lemma lnorm_eval (d : F) (X : ℕ → F × F) (m : ℕ) :
    ∃ a b : F, eval (NF (K := K) F d) X (lnorm (2 * m)) = (d ^ m * a, d ^ m * b) := by
  induction m with
  | zero => exact ⟨(X 0).1, (X 0).2, by simp [lnorm, eval]⟩
  | succ m ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨a * (X (2 * m + 1)).2 * (X (2 * m + 2)).2, b * (X (2 * m + 1)).2 * (X (2 * m + 2)).2, ?_⟩
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [lnorm, eval, h]
    ext <;> simp <;> ring

/-- **`prop:piNF` (C)**, first part: the identity (eq:L2nu) `(⋯((x_0x_1)x_2)⋯)x_{2ν} = 0` holds in
`𝐍(𝓕, d)` when `d^ν = 0` -/
theorem prop_piNF_L2nu {d : F} {ν : ℕ} (hν : d ^ ν = 0) (X : ℕ → F × F) :
    eval (NF (K := K) F d) X (lnorm (2 * ν)) = 0 := by
  obtain ⟨a, b, h⟩ := lnorm_eval (K := K) d X ν
  rw [h, hν]; simp

end DNov
