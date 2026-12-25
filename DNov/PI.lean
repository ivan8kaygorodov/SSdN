import DNov.ThmFS2

/-!
# §7: polynomial identities — monomials and Lemma `lem:pigenF`

Nonassociative monomials are binary trees `Tr` with leaves `x_k`.
* `hd w` = `h(w)`, the index of the first variable; `mm w k` = `m_k(w)`, the number of
  submonomials of `w` beginning with `x_k`, minus one (for multilinear `w`);
* `cP w`, `cQ w` = `P_w`, `Q_w` of `prop:ks` (A): `P_w = ∏ c_k`, `c_k = α_k` if `m_k(w)` is odd and
  `β_k` otherwise, `Q_w` = `P_w` with `α_{h(w)}`, `β_{h(w)}` interchanged;
* `pp w = ∑_k ⌊m_k(w)/2⌋`, `qq w = pp w + [m_{h(w)}(w) odd]`;
* `lem_pigenF`: `w(X₁,…,X_n) = (d^{q(w)} Q_w, d^{p(w)} P_w)` in `𝐍(𝓕,d)`.
-/

set_option linter.unusedSectionVars false

namespace DNov

/-- nonassociative monomials -/
inductive Tr
  | leaf (k : ℕ)
  | node (u v : Tr)

namespace Tr

/-- the variables of a monomial -/
def vars : Tr → Finset ℕ
  | leaf k => {k}
  | node u v => vars u ∪ vars v

/-- `h(w)` -/
def hd : Tr → ℕ
  | leaf k => k
  | node u _ => hd u

/-- `m_k(w)` -/
def mm : Tr → ℕ → ℕ
  | leaf _, _ => 0
  | node u v, k => mm u k + mm v k + if k = hd u then 1 else 0

/-- multilinear monomials -/
def ML : Tr → Prop
  | leaf _ => True
  | node u v => ML u ∧ ML v ∧ Disjoint (vars u) (vars v)

/-- the value of a monomial in an algebra -/
def eval {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (μ : Mult K V) (X : ℕ → V) : Tr → V
  | leaf k => X k
  | node u v => μ (eval μ X u) (eval μ X v)

lemma hd_mem : ∀ w : Tr, hd w ∈ vars w
  | leaf k => by simp [hd, vars]
  | node u v => by simp only [hd, vars]; exact Finset.mem_union_left _ (hd_mem u)

lemma mm_not_mem : ∀ (w : Tr) {k : ℕ}, k ∉ vars w → mm w k = 0
  | leaf _, _, _ => rfl
  | node u v, k, hk => by
    simp only [vars, Finset.mem_union, not_or] at hk
    simp only [mm, mm_not_mem u hk.1, mm_not_mem v hk.2, zero_add]
    rw [if_neg]; rintro rfl; exact hk.1 (hd_mem u)

open Classical in
/-- `P_w` -/
noncomputable def cP {R : Type*} [CommMonoid R] (w : Tr) (α β : ℕ → R) : R :=
  ∏ k ∈ vars w, if Odd (mm w k) then α k else β k

open Classical in
/-- `Q_w` -/
noncomputable def cQ {R : Type*} [CommMonoid R] (w : Tr) (α β : ℕ → R) : R :=
  ∏ k ∈ vars w, if Odd (mm w k + if k = hd w then 1 else 0) then α k else β k

/-- `p(w)` -/
def pp (w : Tr) : ℕ := ∑ k ∈ vars w, mm w k / 2

open Classical in
/-- `q(w)` -/
noncomputable def qq (w : Tr) : ℕ := pp w + if Odd (mm w (hd w)) then 1 else 0

lemma succ_div_two (m : ℕ) : (m + 1) / 2 = m / 2 + if Odd m then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h; omega
  · rw [Nat.not_odd_iff_even] at h; obtain ⟨j, rfl⟩ := h; omega

section node
variable {u v : Tr} (hd' : Disjoint (vars u) (vars v))
include hd'

lemma mm_node_v {k : ℕ} (hk : k ∈ vars v) : mm (node u v) k = mm v k := by
  have hku : k ∉ vars u := fun h => Finset.disjoint_left.1 hd' h hk
  simp only [mm, mm_not_mem u hku, zero_add]
  rw [if_neg]; · simp
  rintro rfl; exact hku (hd_mem u)

lemma mm_node_u {k : ℕ} (hk : k ∈ vars u) :
    mm (node u v) k = mm u k + if k = hd u then 1 else 0 := by
  have hkv : k ∉ vars v := fun h => Finset.disjoint_left.1 hd' hk h
  simp only [mm, mm_not_mem v hkv, add_zero]

lemma cP_node {R : Type*} [CommMonoid R] (α β : ℕ → R) :
    cP (node u v) α β = cQ u α β * cP v α β := by
  classical
  unfold cP cQ
  rw [vars, Finset.prod_union hd']
  congr 1
  · exact Finset.prod_congr rfl fun k hk => by rw [mm_node_u hd' hk]
  · exact Finset.prod_congr rfl fun k hk => by rw [mm_node_v hd' hk]

lemma cQ_node {R : Type*} [CommMonoid R] (α β : ℕ → R) :
    cQ (node u v) α β = cP u α β * cP v α β := by
  classical
  unfold cP cQ
  rw [vars, Finset.prod_union hd']
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [mm_node_u hd' hk, show hd (node u v) = hd u from rfl]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; subst_vars; simp_all [Nat.odd_add]) |
      (simp_all [Nat.odd_add])
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hku : k ≠ hd u := fun h => Finset.disjoint_left.1 hd' (h ▸ hd_mem u) hk
    rw [mm_node_v hd' hk, show hd (node u v) = hd u from rfl, if_neg hku, add_zero]

lemma pp_node : pp (node u v) = qq u + pp v := by
  classical
  unfold pp qq
  rw [vars, Finset.sum_union hd']
  have h1 : ∑ k ∈ vars v, mm (node u v) k / 2 = ∑ k ∈ vars v, mm v k / 2 :=
    Finset.sum_congr rfl fun k hk => by rw [mm_node_v hd' hk]
  have h2 : ∑ k ∈ vars u, mm (node u v) k / 2 =
      ∑ k ∈ vars u, mm u k / 2 + if Odd (mm u (hd u)) then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (hd_mem u), ← Finset.add_sum_erase _ _ (hd_mem u),
      mm_node_u hd' (hd_mem u), if_pos rfl, succ_div_two]
    have : ∑ k ∈ (vars u).erase (hd u), mm (node u v) k / 2 =
        ∑ k ∈ (vars u).erase (hd u), mm u k / 2 :=
      Finset.sum_congr rfl fun k hk => by
        rw [mm_node_u hd' (Finset.mem_of_mem_erase hk), if_neg (Finset.ne_of_mem_erase hk), add_zero]
    rw [this]; ring
  rw [h1, h2]; rfl

lemma qq_node : qq (node u v) = pp u + pp v + 1 := by
  classical
  unfold qq
  rw [pp_node hd', show hd (node u v) = hd u from rfl, mm_node_u hd' (hd_mem u), if_pos rfl]
  unfold qq
  by_cases h : Odd (mm u (hd u))
  · rw [if_pos h, if_neg (by rw [Nat.odd_add_one, not_not]; exact h)]; ring
  · rw [if_neg h, if_pos (by rw [Nat.odd_add_one]; exact h)]; ring

end node

end Tr

open Tr

/-- **Lemma `lem:pigenF`**: `w(X₁,…,X_n) = (d^{q(w)} Q_w(α,β), d^{p(w)} P_w(α,β))` in `𝐍(𝓕,d)`,
for a commutative algebra `𝓕` and multilinear `w` -/
theorem lem_pigenF {K F : Type*} [Field K] [CommRing F] [Algebra K F] (d : F) (X : ℕ → F × F) :
    ∀ w : Tr, ML w → eval (NF (K := K) F d) X w =
      (d ^ qq w * cQ w (fun k => (X k).1) (fun k => (X k).2),
       d ^ pp w * cP w (fun k => (X k).1) (fun k => (X k).2))
  | leaf k, _ => by
    have : (leaf k).mm k = 0 := rfl
    simp [eval, qq, pp, cQ, cP, vars, hd, this]
  | node u v, ⟨hu, hv, hdj⟩ => by
    rw [eval, lem_pigenF d X u hu, lem_pigenF d X v hv, NF_apply, cP_node hdj, cQ_node hdj,
      pp_node hdj, qq_node hdj]
    ext <;> simp only <;> ring

end DNov
