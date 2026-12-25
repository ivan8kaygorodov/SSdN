import DNov.Tideal

/-!
# §7: the identities (eq:anov), (eq:rc), (eq:L2nu) as polynomials; monomials which are
consequences of (eq:L2nu)
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical

universe u

variable {K : Type u} [Field K]

/-- (eq:anov): `(yx)z + y(xz) − (xy)z − x(yz)` -/
noncomputable def anovP : Tr →₀ K :=
  Finsupp.single (node (node (leaf 1) (leaf 0)) (leaf 2)) 1 +
  Finsupp.single (node (leaf 1) (node (leaf 0) (leaf 2))) 1 -
  Finsupp.single (node (node (leaf 0) (leaf 1)) (leaf 2)) 1 -
  Finsupp.single (node (leaf 0) (node (leaf 1) (leaf 2))) 1

/-- (eq:rc): `(xy)z − (xz)y` -/
noncomputable def rcP : Tr →₀ K :=
  Finsupp.single (node (node (leaf 0) (leaf 1)) (leaf 2)) 1 -
  Finsupp.single (node (node (leaf 0) (leaf 2)) (leaf 1)) 1

/-- (eq:L2nu): `(⋯((x_0x_1)x_2)⋯)x_{2ν}` -/
noncomputable def L2nuP (ν : ℕ) : Tr →₀ K := Finsupp.single (lnorm (2 * ν)) 1

lemma anovP_ident {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V}
    (h : IsDNov (-1 : K) μ) : IsIdent μ (anovP (K := K)) := by
  intro X
  rw [evalP_lc]
  simp only [anovP, map_add, map_sub, Finsupp.linearCombination_single, one_smul, eval]
  have := h.1 (X 0) (X 1) (X 2)
  simp only [neg_one_smul] at this
  linear_combination (norm := module) this

lemma rcP_ident {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V} {δ : K}
    (h : IsDNov δ μ) : IsIdent μ (rcP (K := K)) := by
  intro X
  rw [evalP_lc]
  simp only [rcP, map_sub, Finsupp.linearCombination_single, one_smul, eval]
  rw [h.2, sub_self]

/-- substitution of monomials into a monomial -/
def trSubst (τ : ℕ → Tr) : Tr → Tr
  | leaf k => τ k
  | node u v => node (trSubst τ u) (trSubst τ v)

lemma substT_single (τ : ℕ → Tr) : ∀ w : Tr,
    substT (fun k => Finsupp.single (τ k) (1 : K)) w = Finsupp.single (trSubst τ w) 1
  | leaf k => rfl
  | node u v => by rw [substT, substT_single τ u, substT_single τ v, mulP_single, mul_one]; rfl

lemma subst_single (σ : ℕ → Tr →₀ K) (w : Tr) : subst σ (Finsupp.single w 1) = substT σ w := by
  simp [subst]

lemma ln_append (u : Tr) (A : List ℕ) (t : ℕ) : Tr.ln u (A ++ [t]) = node (Tr.ln u A) (leaf t) := by
  induction A generalizing u with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, Tr.ln]; exact ih _

/-- the substitution `x₀ ↦ u`, `x₁ ↦ r`, `x_{i+2} ↦ x_{f i}` -/
def tauS (u r : Tr) (f : ℕ → ℕ) (i : ℕ) : Tr :=
  if i = 0 then u else if i = 1 then r else leaf (f (i - 2))

/-- a left-normed chain `(⋯((u r) x_{f 0})⋯) x_{f (m−1)}` is a substitution instance of
`lnorm (m+1)` -/
lemma ln_eq_trSubst (u r : Tr) (f : ℕ → ℕ) : ∀ m : ℕ,
    Tr.ln (node u r) ((List.range m).map f) = trSubst (tauS u r f) (lnorm (m + 1))
  | 0 => by simp [Tr.ln, lnorm, trSubst, tauS]
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, ln_append, ln_eq_trSubst u r f m]
    conv_rhs => rw [lnorm, trSubst]
    simp [trSubst, tauS]

lemma list_eq_map_getD (A : List ℕ) : A = (List.range A.length).map (fun i => A.getD i 0) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, h1]

/-- a left-normed chain with at least `2ν` right factors at the head is a consequence of
(eq:L2nu) -/
lemma cons_ln {ν : ℕ} (hν : 1 ≤ ν) (u r : Tr) (A : List ℕ) (hA : 2 * ν ≤ A.length + 1) :
    Cons {L2nuP (K := K) ν} (Finsupp.single (Tr.ln (node u r) A) 1) := by
  obtain ⟨A1, A2, rfl, hA1⟩ : ∃ A1 A2, A = A1 ++ A2 ∧ A1.length + 1 = 2 * ν :=
    ⟨A.take (2 * ν - 1), A.drop (2 * ν - 1), (List.take_append_drop _ _).symm,
      by rw [List.length_take]; omega⟩
  have h1 : Cons {L2nuP (K := K) ν} (Finsupp.single (Tr.ln (node u r) A1) 1) := by
    rw [list_eq_map_getD A1, ln_eq_trSubst, hA1, ← substT_single, ← subst_single]
    exact Cons.subst _ (Cons.gen rfl)
  clear hA
  induction A2 using List.reverseRecOn with
  | nil => simpa using h1
  | append_singleton A2 t ih =>
    rw [← List.append_assoc, ln_append,
      show Finsupp.single (node (Tr.ln (node u r) (A1 ++ A2)) (leaf t)) (1 : K) =
        mulP (Finsupp.single (Tr.ln (node u r) (A1 ++ A2)) 1) (Finsupp.single (leaf t) 1) by
        rw [mulP_single, mul_one]]
    exact Cons.mulR _ ih

end DNov
