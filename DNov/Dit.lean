import DNov.ThmG

/-!
# [dit11] is proved: multilinear monomials with the same `I(w)` coincide in bicommutative algebras

`DIT K` (the form of [dit11, Dzhumadil'daev–Ismailov–Tulenbaev] used in `prop:piW`) says: in every
bicommutative algebra, two multilinear monomials `w, w'` in the same variables with `I(w) = I(w')`
have the same value. We prove it.

* `lc`, `rc` — `x(yz) = y(xz)` and `(xy)z = (xz)y`; `comm2` — `B²` is commutative:
  `(xy)(zt) = (zt)(xy)`;
* `Rch x [b₁,…,b_q] = (⋯((x b₁) b₂)⋯) b_q` and the canonical value
  `Tc [a₁,…,a_p] bs = a₁(a₂(⋯(a_{p-1} · Rch a_p bs)⋯))`; it does not depend on the order of the `a`'s
  (`Tc_perm1`) or of the `b`'s (`Tc_perm2`);
* `Tc_mul_leaf`, `Tc_mul_Tc` — the products of canonical values are canonical;
* `eval_canon` — the value of a multilinear monomial `w` of degree `≥ 2` is
  `Tc (I(w)) (vars w ∖ I(w))`;
* `dit_proved : DIT K`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr

universe u

section Alg

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V}
  (h : IsDNov (0 : K) μ)
include h

lemma lc (x y z : V) : μ x (μ y z) = μ y (μ x z) := by
  have := h.1 x y z; simpa using this

lemma rc (x y z : V) : μ (μ x y) z = μ (μ x z) y := h.2 x y z

/-- `B²` is commutative -/
lemma comm2 (x y z t : V) : μ (μ x y) (μ z t) = μ (μ z t) (μ x y) := by
  rw [lc h (μ x y) z t, rc h x y t, ← lc h (μ x t) z y, rc h x t (μ z y), lc h x z y,
    ← rc h z (μ x y) t]

end Alg

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `Rch x [b₁,…,b_q] = (⋯((x b₁) b₂)⋯) b_q` -/
def Rch (μ : Mult K V) : V → List V → V
  | x, [] => x
  | x, b :: bs => Rch μ (μ x b) bs

/-- the canonical value `a₁(a₂(⋯(a_{p-1} · Rch a_p bs)⋯))` -/
def Tc (μ : Mult K V) : List V → List V → V
  | [], _ => 0
  | [a], bs => Rch μ a bs
  | a :: a' :: as, bs => μ a (Tc μ (a' :: as) bs)

variable {μ : Mult K V}

lemma Tc_single (a : V) (bs : List V) : Tc μ [a] bs = Rch μ a bs := rfl

lemma Tc_cons (a : V) {as : List V} (has : as ≠ []) (bs : List V) :
    Tc μ (a :: as) bs = μ a (Tc μ as bs) := by
  cases as with
  | nil => exact absurd rfl has
  | cons a' as => rfl

lemma Rch_append (x : V) (bs : List V) (b : V) : Rch μ x (bs ++ [b]) = μ (Rch μ x bs) b := by
  induction bs generalizing x with
  | nil => rfl
  | cons c bs ih => exact ih (μ x c)

section
variable (h : IsDNov (0 : K) μ)
include h

lemma Rch_perm {bs bs' : List V} (hp : bs.Perm bs') : ∀ x, Rch μ x bs = Rch μ x bs' := by
  induction hp with
  | nil => intro x; rfl
  | cons a _ ih => intro x; exact ih (μ x a)
  | swap a b l => intro x; show Rch μ (μ (μ x b) a) l = Rch μ (μ (μ x a) b) l; rw [rc h]
  | trans _ _ ih1 ih2 => intro x; rw [ih1, ih2]

lemma Rch_G (bs : List V) : ∀ a b c : V,
    μ (Rch μ c bs) (μ a b) = μ (Rch μ a bs) (μ c b) := by
  induction bs using List.reverseRecOn with
  | nil => intro a b c; exact lc h c a b
  | append_singleton l b' ih =>
    intro a b c
    rw [Rch_append, Rch_append, rc h, ih, ← rc h]

lemma Rch_K (l : List V) (b a c : V) :
    μ a (Rch μ c (l ++ [b])) = μ c (Rch μ a (l ++ [b])) := by
  rw [Rch_append, Rch_append, lc h a, lc h c, Rch_G h]

lemma Tc_perm1 {bs : List V} (hbs : bs ≠ []) {as as' : List V} (hp : as.Perm as') :
    Tc μ as bs = Tc μ as' bs := by
  induction hp with
  | nil => rfl
  | @cons x l1 l2 hp ih =>
    rcases eq_or_ne l1 [] with rfl | hl1
    · rw [List.Perm.nil_eq hp]
    · have hl2 : l2 ≠ [] := fun h2 => hl1 (List.Perm.eq_nil (h2 ▸ hp))
      rw [Tc_cons x hl1, Tc_cons x hl2, ih]
  | swap x y l =>
    rcases eq_or_ne l [] with rfl | hl
    · show μ y (Rch μ x bs) = μ x (Rch μ y bs)
      obtain ⟨L, b, rfl⟩ : ∃ L b, bs = L ++ [b] :=
        ⟨bs.dropLast, bs.getLast hbs, (List.dropLast_append_getLast hbs).symm⟩
      exact Rch_K h L b y x
    · rw [Tc_cons y (List.cons_ne_nil _ _), Tc_cons x hl, Tc_cons x (List.cons_ne_nil _ _),
        Tc_cons y hl, lc h]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

lemma Tc_perm2 {bs bs' : List V} (hp : bs.Perm bs') : ∀ as : List V, Tc μ as bs = Tc μ as bs' := by
  intro as
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases eq_or_ne as [] with rfl | has
    · exact Rch_perm h hp a
    · rw [Tc_cons a has, Tc_cons a has, ih]

lemma Tc_prod {as bs : List V} (has : as ≠ []) (hbs : bs ≠ []) : ∃ p q, Tc μ as bs = μ p q := by
  obtain ⟨L, b, rfl⟩ : ∃ L b, bs = L ++ [b] :=
    ⟨bs.dropLast, bs.getLast hbs, (List.dropLast_append_getLast hbs).symm⟩
  cases as with
  | nil => exact absurd rfl has
  | cons a as =>
    rcases eq_or_ne as [] with rfl | has'
    · exact ⟨_, b, by rw [Tc_single, Rch_append]⟩
    · exact ⟨a, _, Tc_cons a has' _⟩

lemma Tc_L1' (a b : V) {as bs : List V} (has : as ≠ []) (hbs : bs ≠ []) :
    μ (μ a b) (Tc μ as bs) = μ a (Tc μ as (bs ++ [b])) := by
  induction as with
  | nil => exact absurd rfl has
  | cons c as ih =>
    rcases eq_or_ne as [] with rfl | has'
    · obtain ⟨p, q, hpq⟩ := Tc_prod h has hbs
      rw [Tc_single, Tc_single, Rch_append, ← Tc_single, hpq, comm2 h, lc h, ← hpq]
    · rw [Tc_cons c has', Tc_cons c has', lc h, ih has', lc h]

/-- `Tc as bs · b = Tc as (bs ++ [b])` -/
lemma Tc_mul_leaf (b : V) {as bs : List V} (has : as ≠ []) (hbs : bs ≠ []) :
    μ (Tc μ as bs) b = Tc μ as (bs ++ [b]) := by
  cases as with
  | nil => exact absurd rfl has
  | cons a as =>
    rcases eq_or_ne as [] with rfl | has'
    · rw [Tc_single, Tc_single, Rch_append]
    · rw [Tc_cons a has', Tc_cons a has', rc h, Tc_L1' h a b has' hbs]

lemma Tc_mul_single (c : V) (ds : List V) (hds : ds ≠ []) : ∀ {as bs : List V}, as ≠ [] → bs ≠ [] →
    μ (Tc μ as bs) (Tc μ [c] ds) = Tc μ (as ++ [c]) (bs ++ ds) := by
  induction ds using List.reverseRecOn with
  | nil => exact absurd rfl hds
  | append_singleton L d ih =>
    intro as bs has hbs
    rw [Tc_single, Rch_append, lc h, Tc_mul_leaf h d has hbs]
    have hbs' : bs ++ [d] ≠ [] := by simp
    rcases eq_or_ne L [] with rfl | hL
    · show μ c (Tc μ as (bs ++ [d])) = _
      rw [← Tc_cons c has, Tc_perm1 h hbs' (List.perm_append_singleton c as).symm]
      simp
    · obtain ⟨p, q, hpq⟩ := Tc_prod h (as := [c]) (by simp) hL
      obtain ⟨p', q', hpq'⟩ := Tc_prod h has hbs'
      rw [← Tc_single, hpq, hpq', comm2 h, ← hpq, ← hpq', ih hL has hbs']
      refine Tc_perm2 h ?_ _
      rw [List.append_assoc]
      exact List.Perm.append_left bs List.perm_append_comm

/-- `Tc as bs · Tc cs ds = Tc (as ++ cs) (bs ++ ds)` -/
lemma Tc_mul_Tc {cs ds : List V} (hcs : cs ≠ []) (hds : ds ≠ []) : ∀ {as bs : List V}, as ≠ [] →
    bs ≠ [] → μ (Tc μ as bs) (Tc μ cs ds) = Tc μ (as ++ cs) (bs ++ ds) := by
  induction cs with
  | nil => exact absurd rfl hcs
  | cons c cs ih =>
    intro as bs has hbs
    rcases eq_or_ne cs [] with rfl | hcs'
    · exact Tc_mul_single h c ds hds has hbs
    · have hbd : bs ++ ds ≠ [] := by simp [hbs]
      rw [Tc_cons c hcs', lc h, ih hcs' has hbs, ← Tc_cons c (by simp [has]),
        Tc_perm1 h hbd List.perm_middle.symm]

end

/-! ### Monomials -/

lemma mem_IW_node (u v : Tr) (k : ℕ) :
    k ∈ IW (node u v) ↔ k = hd u ∨ k ∈ IW u ∨ k ∈ IW v := by
  rw [IW, IW, IW, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [vars, Finset.mem_union, Tr.mm]
  constructor
  · rintro ⟨hk, h1⟩
    by_cases hkh : k = hd u
    · exact Or.inl hkh
    · rw [if_neg hkh] at h1
      right
      by_cases hu : 1 ≤ Tr.mm u k
      · left
        refine ⟨?_, hu⟩
        by_contra hn; rw [mm_not_mem u hn] at hu; omega
      · right
        have hv : 1 ≤ Tr.mm v k := by omega
        refine ⟨?_, hv⟩
        by_contra hn; rw [mm_not_mem v hn] at hv; omega
  · rintro (rfl | ⟨hk, h1⟩ | ⟨hk, h1⟩)
    · exact ⟨Or.inl (hd_mem u), by simp⟩
    · exact ⟨Or.inl hk, by omega⟩
    · exact ⟨Or.inr hk, by omega⟩

lemma not_mem_IW_leaf (j k : ℕ) : k ∉ IW (leaf j) := by simp [IW, Tr.mm]

lemma IW_sub (w : Tr) : IW w ⊆ vars w := Finset.filter_subset _ _

lemma hd_mem_IW (u v : Tr) : hd (node u v) ∈ IW (node u v) :=
  (mem_IW_node u v _).2 (Or.inl rfl)

/-- the complement `vars w ∖ I(w)` is nonempty -/
lemma J_ne : ∀ w : Tr, ML w → (vars w \ IW w).Nonempty
  | leaf k, _ => ⟨k, by simp [vars, not_mem_IW_leaf]⟩
  | node u v, ⟨_, hv, hdj⟩ => by
    obtain ⟨k, hk⟩ := J_ne v hv
    rw [Finset.mem_sdiff] at hk
    refine ⟨k, Finset.mem_sdiff.2 ⟨by simp [vars, hk.1], fun h => ?_⟩⟩
    rcases (mem_IW_node u v k).1 h with rfl | h | h
    · exact Finset.disjoint_left.1 hdj (hd_mem u) hk.1
    · exact Finset.disjoint_left.1 hdj (IW_sub u h) hk.1
    · exact hk.2 h

/-- a finset as a list of values -/
noncomputable def LF (X : ℕ → V) (A : Finset ℕ) : List V := A.toList.map X

lemma LF_ne (X : ℕ → V) {A : Finset ℕ} (hA : A.Nonempty) : LF X A ≠ [] := by
  simp [LF, hA.ne_empty]

lemma LF_perm (X : ℕ → V) {A : Finset ℕ} {l : List ℕ} (hl : l.Nodup) (hm : ∀ k, k ∈ A ↔ k ∈ l) :
    (LF X A).Perm (l.map X) :=
  ((List.perm_ext_iff_of_nodup (Finset.nodup_toList A) hl).2 fun k => by
    rw [Finset.mem_toList, hm]).map X

lemma nodup_app {A B : Finset ℕ} (h : Disjoint A B) : (A.toList ++ B.toList).Nodup :=
  List.nodup_append.2 ⟨Finset.nodup_toList A, Finset.nodup_toList B, fun a ha b hb hab => by
    rw [Finset.mem_toList] at ha hb; subst hab; exact Finset.disjoint_left.1 h ha hb⟩

lemma mem_J_node {u v : Tr} (hdj : Disjoint (vars u) (vars v)) (k : ℕ) :
    k ∈ vars (node u v) \ IW (node u v) ↔ (k ∈ vars u \ IW u ∧ k ≠ hd u) ∨ k ∈ vars v \ IW v := by
  simp only [Finset.mem_sdiff, mem_IW_node, vars, Finset.mem_union, not_or]
  constructor
  · rintro ⟨hk | hk, h1, h2, h3⟩
    · exact Or.inl ⟨⟨hk, h2⟩, h1⟩
    · exact Or.inr ⟨hk, h3⟩
  · rintro (⟨⟨hk, h2⟩, h1⟩ | ⟨hk, h3⟩)
    · exact ⟨Or.inl hk, h1, h2, fun h => Finset.disjoint_left.1 hdj hk (IW_sub v h)⟩
    · refine ⟨Or.inr hk, fun h => ?_, fun h => ?_, h3⟩
      · subst h; exact Finset.disjoint_left.1 hdj (hd_mem u) hk
      · exact Finset.disjoint_left.1 hdj (IW_sub u h) hk

lemma J_leaf (a : ℕ) : vars (leaf a) \ IW (leaf a) = {a} := by
  ext k; simp [vars, not_mem_IW_leaf]

section
variable (h : IsDNov (0 : K) μ)
include h

/-- the value of a multilinear monomial of degree `≥ 2` is canonical -/
theorem eval_canon (X : ℕ → V) : ∀ u v : Tr, ML (node u v) →
    eval μ X (node u v) = Tc μ (LF X (IW (node u v))) (LF X (vars (node u v) \ IW (node u v)))
  | leaf a, leaf b, ⟨_, _, hdj⟩ => by
    have hab : a ≠ b := by simpa [vars] using hdj
    have h1 : IW (node (leaf a) (leaf b)) = {a} := by
      ext k; rw [mem_IW_node]; simp [not_mem_IW_leaf, hd]
    have h2 : vars (node (leaf a) (leaf b)) \ IW (node (leaf a) (leaf b)) = {b} := by
      ext k; rw [mem_J_node hdj, J_leaf, J_leaf]; simp [hd]
    rw [h2, h1]; simp [LF, eval, Tc_single, Rch]
  | leaf a, node v1 v2, ⟨_, hv, hdj⟩ => by
    have ih := eval_canon X v1 v2 hv
    have haI : a ∉ IW (node v1 v2) := fun h' =>
      Finset.disjoint_left.1 hdj (by simp [vars]) (IW_sub _ h')
    have hJ := LF_ne X (J_ne _ (show ML (node (leaf a) (node v1 v2)) from ⟨trivial, hv, hdj⟩))
    have p1 : (LF X (IW (node (leaf a) (node v1 v2)))).Perm (X a :: LF X (IW (node v1 v2))) :=
      LF_perm X (l := a :: (IW (node v1 v2)).toList)
        (List.nodup_cons.2 ⟨by simpa using haI, Finset.nodup_toList _⟩) fun k => by
          rw [mem_IW_node]; simp [not_mem_IW_leaf, hd]
    have p2 : (LF X (vars (node (leaf a) (node v1 v2)) \ IW (node (leaf a) (node v1 v2)))).Perm
        (LF X (vars (node v1 v2) \ IW (node v1 v2))) :=
      LF_perm X (Finset.nodup_toList _) fun k => by
        rw [mem_J_node hdj, J_leaf, Finset.mem_toList]; simp [hd]
    rw [eval, ih, Tc_perm1 h hJ p1, Tc_perm2 h p2, Tc_cons _ (LF_ne X ⟨_, hd_mem_IW v1 v2⟩)]
    rfl
  | node u1 u2, leaf b, ⟨hu, _, hdj⟩ => by
    have ih := eval_canon X u1 u2 hu
    have hbJ : b ∉ vars (node u1 u2) \ IW (node u1 u2) := fun h' =>
      Finset.disjoint_left.1 hdj (Finset.mem_sdiff.1 h').1 (by simp [vars])
    have p2 : (LF X (vars (node (node u1 u2) (leaf b)) \ IW (node (node u1 u2) (leaf b)))).Perm
        (LF X (vars (node u1 u2) \ IW (node u1 u2)) ++ [X b]) := by
      refine (LF_perm X (l := (vars (node u1 u2) \ IW (node u1 u2)).toList ++ [b])
        (List.nodup_append.2 ⟨Finset.nodup_toList _, List.nodup_singleton b, ?_⟩) (fun k => ?_)).trans
        (by simp [LF])
      · intro x hx y hy hxy; simp at hy; subst hy hxy; exact hbJ (by simpa using hx)
      · rw [mem_J_node hdj, J_leaf]; simp only [List.mem_append, Finset.mem_toList,
          List.mem_singleton, Finset.mem_singleton]
        constructor
        · rintro (⟨h1, _⟩ | h1); exacts [Or.inl h1, Or.inr h1]
        · rintro (h1 | h1)
          · refine Or.inl ⟨h1, fun he => (Finset.mem_sdiff.1 h1).2 (he ▸ hd_mem_IW u1 u2)⟩
          · exact Or.inr h1
    have hI : IW (node (node u1 u2) (leaf b)) = IW (node u1 u2) := by
      ext k; rw [mem_IW_node]; simp only [not_mem_IW_leaf, or_false]
      constructor
      · rintro (rfl | h'); exacts [hd_mem_IW u1 u2, h']
      · exact Or.inr
    rw [Tc_perm2 h p2, hI, eval, ih]
    exact Tc_mul_leaf h _ (LF_ne X ⟨_, hd_mem_IW u1 u2⟩) (LF_ne X (J_ne _ hu))
  | node u1 u2, node v1 v2, ⟨hu, hv, hdj⟩ => by
    have ihu := eval_canon X u1 u2 hu
    have ihv := eval_canon X v1 v2 hv
    rw [eval, ihu, ihv, Tc_mul_Tc h (LF_ne X ⟨_, hd_mem_IW v1 v2⟩) (LF_ne X (J_ne _ hv))
      (LF_ne X ⟨_, hd_mem_IW u1 u2⟩) (LF_ne X (J_ne _ hu))]
    have dI : Disjoint (IW (node u1 u2)) (IW (node v1 v2)) :=
      Finset.disjoint_of_subset_left (IW_sub _) (Finset.disjoint_of_subset_right (IW_sub _) hdj)
    have dJ : Disjoint (vars (node u1 u2) \ IW (node u1 u2)) (vars (node v1 v2) \ IW (node v1 v2)) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hdj)
    have e1 : LF X (IW (node u1 u2)) ++ LF X (IW (node v1 v2)) =
        ((IW (node u1 u2)).toList ++ (IW (node v1 v2)).toList).map X := by simp [LF]
    have e2 : LF X (vars (node u1 u2) \ IW (node u1 u2)) ++ LF X (vars (node v1 v2) \ IW (node v1 v2)) =
        ((vars (node u1 u2) \ IW (node u1 u2)).toList ++
          (vars (node v1 v2) \ IW (node v1 v2)).toList).map X := by simp [LF]
    rw [e1, e2]
    have hJne : LF X (vars (node (node u1 u2) (node v1 v2)) \ IW (node (node u1 u2) (node v1 v2))) ≠ [] :=
      LF_ne X (J_ne _ (show ML (node (node u1 u2) (node v1 v2)) from ⟨hu, hv, hdj⟩))
    rw [Tc_perm1 h hJne (LF_perm X (nodup_app dI) fun k => by
      rw [mem_IW_node, List.mem_append, Finset.mem_toList, Finset.mem_toList]
      constructor
      · rintro (rfl | h1 | h1); exacts [Or.inl (hd_mem_IW u1 u2), Or.inl h1, Or.inr h1]
      · rintro (h1 | h1); exacts [Or.inr (Or.inl h1), Or.inr (Or.inr h1)]),
      Tc_perm2 h (LF_perm X (nodup_app dJ) fun k => by
      rw [mem_J_node hdj, List.mem_append, Finset.mem_toList, Finset.mem_toList]
      constructor
      · rintro (⟨h1, _⟩ | h1); exacts [Or.inl h1, Or.inr h1]
      · rintro (h1 | h1)
        · exact Or.inl ⟨h1, fun he => (Finset.mem_sdiff.1 h1).2 (he ▸ hd_mem_IW u1 u2)⟩
        · exact Or.inr h1)]
termination_by u v => sizeOf u + sizeOf v
decreasing_by all_goals simp_wf; omega

end

/-- **[dit11]** (in the form used in `prop:piW`) is proved: in a bicommutative algebra, multilinear
monomials in the same variables with the same `I(w)` have the same value -/
theorem dit_proved (K : Type u) [Field K] : DIT K := by
  intro V _ _ μ hμ w w' hw hw' hv hI X
  cases w with
  | leaf k =>
    cases w' with
    | leaf k' =>
      have : k = k' := by simpa [vars] using hv
      subst this; rfl
    | node u v =>
      exfalso; have := hd_mem_IW u v; rw [← hI] at this; exact not_mem_IW_leaf _ _ this
  | node u v =>
    cases w' with
    | leaf k' =>
      exfalso; have := hd_mem_IW u v; rw [hI] at this; exact not_mem_IW_leaf _ _ this
    | node u' v' => rw [eval_canon hμ X u v hw, eval_canon hμ X u' v' hw', hI, hv]

end DNov
