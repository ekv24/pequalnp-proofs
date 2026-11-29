import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

namespace PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers PEqualNP.CircuitLowerBounds

def isCharged : GateOp → Bool
  | GateOp.and | GateOp.or => true
  | _ => false

def chargedCount (gs : List Gate) : ℕ :=
  (gs.filter fun g => isCharged g.op).length

theorem chargedCount_append (gs hs : List Gate) :
    chargedCount (gs ++ hs) = chargedCount gs + chargedCount hs := by
  simp [chargedCount, List.filter_append]

theorem chargedCount_norm (gs : List Gate) :
    chargedCount (gs.map normGate) = chargedCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change chargedCount ([normGate g] ++ gs.map normGate) = chargedCount ([g] ++ gs)
    rw [chargedCount_append, chargedCount_append, ih]
    obtain ⟨op, ins⟩ := g
    cases op <;> rfl

theorem simplify_charged (g : Gate) (m : ℕ) (ins : List Stat)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hnot : g.op = GateOp.not → ins.length ≤ 1) :
    chargedCount (simplify g.op m ins).1.toList ≤ chargedCount [g] ∧
      (chargedCount (simplify g.op m ins).1.toList = chargedCount [g] →
        (∃ j, (simplify g.op m ins).2 = Stat.wire j) → ∀ c, Stat.const c ∉ ins) := by
  obtain ⟨op, args⟩ := g
  change op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not at hop
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;>
      (try cases a) <;> (try cases d) <;> simp [simplify, simpAnd, chargedCount, isCharged]
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;>
      (try cases a) <;> (try cases d) <;> simp [simplify, simpOr, chargedCount, isCharged]
  · have hlen := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩
    · simp [simplify, simpNot, chargedCount, isCharged]
    · cases a <;> simp [simplify, simpNot, chargedCount, isCharged]
    · simp only [List.length_cons] at hlen <;> omega

theorem elimStep_charged_le (m : ℕ) (acc : List Stat × List Gate) (g : Gate)
    (hg : NOk g) :
    chargedCount (elimStep m acc g).2 ≤ chargedCount acc.2 + chargedCount [g] := by
  change chargedCount (acc.2 ++ (simplify g.op (m + acc.2.length)
    (g.inputs.map fun a => acc.1.getD a (Stat.const false))).1.toList) ≤ _
  rw [chargedCount_append]
  exact Nat.add_le_add_left (simplify_charged g _ _ hg.1.1 (by
    intro h
    simpa using hg.2 h)).1 _

theorem elim_charged_le (m : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate, (∀ g ∈ gs, NOk g) →
      chargedCount (elim m gs acc).2 ≤ chargedCount acc.2 + chargedCount gs := by
  induction gs with
  | nil => intro acc _; simp [elim, chargedCount]
  | cons g gs ih =>
    intro acc hok
    have hs := elimStep_charged_le m acc g (hok g List.mem_cons_self)
    have ht := ih (elimStep m acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    change chargedCount (elim m gs (elimStep m acc g)).2 ≤
      chargedCount acc.2 + chargedCount ([g] ++ gs)
    rw [chargedCount_append]
    omega

def WireIndependent {k : ℕ} (i : Fin k) (L : List (Finset (Fin k))) (stats : List Stat) : Prop :=
  L.length = stats.length ∧
    ∀ j w : ℕ, stats.getD j (Stat.const false) = Stat.wire w → i ∉ L.getD j ∅

theorem wireIndependent_init (n : ℕ) (b : Bool) :
    WireIndependent (Fin.last n) (inputSupps (n + 1)) (initStats n b) := by
  refine ⟨by simp [inputSupps, initStats], ?_⟩
  intro j w hw
  apply inputSupps_noread n
  intro e
  subst j
  have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
    getD_snoc_len _ _ _ _ (by simp)
  rw [hb] at hw
  cases hw

theorem wireIndependent_elimStep {k : ℕ} (i : Fin k) (m : ℕ)
    (L : List (Finset (Fin k))) (acc : List Stat × List Gate) (g : Gate)
    (hg : NOk g) (hL : WireIndependent i L acc.1)
    (heq : chargedCount (elimStep m acc g).2 = chargedCount acc.2 + chargedCount [g]) :
    WireIndependent i (L ++ [gateSupp L g]) (elimStep m acc g).1 := by
  let ins := g.inputs.map fun a => acc.1.getD a (Stat.const false)
  let r := simplify g.op (m + acc.2.length) ins
  have hr : chargedCount r.1.toList = chargedCount [g] := by
    change chargedCount (acc.2 ++ r.1.toList) = _ at heq
    rw [chargedCount_append] at heq
    omega
  refine ⟨by simp [elimStep, hL.1], ?_⟩
  intro j w hw
  change (acc.1 ++ [r.2]).getD j (Stat.const false) = Stat.wire w at hw
  by_cases hj : j = L.length
  · subst j
    rw [getD_snoc_len _ _ _ _ hL.1.symm] at hw
    rw [getD_snoc_eq]
    intro hi
    obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hi
    have hno := (simplify_charged g _ ins hg.1.1 (by
      intro h
      simpa [ins] using hg.2 h)).2 hr ⟨w, hw⟩
    cases harg : acc.1.getD a (Stat.const false) with
    | const c => exact hno c (List.mem_map.2 ⟨a, ha, harg⟩)
    | wire u => exact hL.2 a u harg hia
  · have hj' : j ≠ acc.1.length := by simpa only [← hL.1] using hj
    rw [getD_snoc_ne _ _ _ _ hj'] at hw
    rw [getD_snoc_ne _ _ _ _ hj]
    exact hL.2 j w hw

theorem wireIndependent_elim {k : ℕ} (i : Fin k) (m : ℕ) (gs : List Gate) :
    ∀ (L : List (Finset (Fin k))) (acc : List Stat × List Gate),
      (∀ g ∈ gs, NOk g) → WireIndependent i L acc.1 →
      chargedCount (elim m gs acc).2 = chargedCount acc.2 + chargedCount gs →
      WireIndependent i (suppsFrom gs L) (elim m gs acc).1 := by
  induction gs with
  | nil => intro L acc _ hL _; exact hL
  | cons g gs ih =>
    intro L acc hok hL heq
    have hg := hok g List.mem_cons_self
    have htail : ∀ g' ∈ gs, NOk g' := fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')
    have hs := elimStep_charged_le m acc g hg
    have ht := elim_charged_le m gs (elimStep m acc g) htail
    change chargedCount (elim m gs (elimStep m acc g)).2 =
      chargedCount acc.2 + chargedCount ([g] ++ gs) at heq
    rw [chargedCount_append] at heq
    have hsEq : chargedCount (elimStep m acc g).2 =
        chargedCount acc.2 + chargedCount [g] := by omega
    have htEq : chargedCount (elim m gs (elimStep m acc g)).2 =
        chargedCount (elimStep m acc g).2 + chargedCount gs := by omega
    exact ih (L ++ [gateSupp L g]) (elimStep m acc g) htail
      (wireIndependent_elimStep i m L acc g hg hL hsEq) htEq

theorem gate_elim_charged (n : ℕ) (C : Circuit) (b : Bool) (hok : FanInTwo C)
    (hdep : ∃ x : Fin (n + 1) → Bool,
      C.eval (List.ofFn (Function.update x (Fin.last n) (!x (Fin.last n)))) ≠ C.eval (List.ofFn x))
    (hnc : ∃ y y' : Fin n → Bool,
      C.eval (List.ofFn (Fin.snoc y b)) ≠ C.eval (List.ofFn (Fin.snoc y' b))) :
    ∃ D : Circuit, FanInTwo D ∧ chargedCount D.gates + 1 ≤ chargedCount C.gates ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = C.eval (List.ofFn (Fin.snoc y b)) := by
  let gs := C.gates.map normGate
  let acc := elim n gs (initStats n b, [])
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g₀ (hok g₀ hg₀)
  have hevg (x : Fin (n + 1) → Bool) :
      (wiresFrom gs (List.ofFn x)).getD C.output false = C.eval (List.ofFn x) := by
    change (wiresFrom (C.gates.map normGate) (List.ofFn x)).getD C.output false = _
    rw [wiresFrom_norm] <;> rfl
  have hval (y : Fin n → Bool) :
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) =
        C.eval (List.ofFn (Fin.snoc y b)) := by
    have hi := inv_elim n (List.ofFn y) (by simp) gs (List.ofFn y ++ [b])
      (initStats n b, []) (fun g hg => (hnok g hg).1) (inv_init n b y)
    have hv := (hi.2 C.output).2
    rw [← ofFn_snoc n y b, hevg] at hv
    exact hv
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst] <;> rfl
  | wire j =>
    have hle : chargedCount acc.2 ≤ chargedCount gs := by
      simpa only [acc, chargedCount, List.filter_nil, List.length_nil, zero_add] using
        elim_charged_le n gs (initStats n b, []) hnok
    have hlt : chargedCount acc.2 + 1 ≤ chargedCount gs := by
      by_contra h
      have heq : chargedCount acc.2 = chargedCount gs := by omega
      have hno := wireIndependent_elim (Fin.last n) n gs (inputSupps (n + 1))
        (initStats n b, []) hnok (wireIndependent_init n b) (by
          change chargedCount acc.2 = chargedCount ([] : List Gate) + chargedCount gs
          simpa [chargedCount] using heq)
      have hout := hno.2 C.output j hst
      obtain ⟨x, hx⟩ := hdep
      apply hx
      have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
        (agree_inputs _ _)).2.2 C.output (by
          intro i hi
          have hne : i ≠ Fin.last n := fun e => hout (e ▸ hi)
          simp [Function.update_of_ne hne])
      rw [← hevg, ← hevg]
      exact hag
    have hc : chargedCount gs = chargedCount C.gates := chargedCount_norm C.gates
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp),
      by simpa only [hc] using hlt, ?_⟩
    intro y
    have hy := hval y
    rw [hst] at hy
    exact hy

def notCount (gs : List Gate) : ℕ :=
  (gs.filter fun g => match g.op with | GateOp.not => true | _ => false).length

theorem chargedCount_add_notCount_le (gs : List Gate) :
    chargedCount gs + notCount gs ≤ gs.length := by
  induction gs with
  | nil => simp [chargedCount, notCount]
  | cons g gs ih =>
    obtain ⟨op, ins⟩ := g
    cases op <;> simp [chargedCount, isCharged, notCount] at ih ⊢ <;> omega

theorem gate_elim_charged_le_five (n : ℕ) (C : Circuit) (b : Bool) (hok : FanInTwo C)
    (hsize : C.gates.length ≤ 8) (hnot : 2 ≤ notCount C.gates)
    (hdep : ∃ x : Fin (n + 1) → Bool,
      C.eval (List.ofFn (Function.update x (Fin.last n) (!x (Fin.last n)))) ≠ C.eval (List.ofFn x))
    (hnc : ∃ y y' : Fin n → Bool,
      C.eval (List.ofFn (Fin.snoc y b)) ≠ C.eval (List.ofFn (Fin.snoc y' b))) :
    ∃ D : Circuit, FanInTwo D ∧ chargedCount D.gates ≤ 5 ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = C.eval (List.ofFn (Fin.snoc y b)) := by
  obtain ⟨D, hD, hdrop, heval⟩ := gate_elim_charged n C b hok hdep hnc
  have hcount := chargedCount_add_notCount_le C.gates
  exact ⟨D, hD, by omega, heval⟩

end PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

namespace PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader

open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

abbrev Acc := List Stat × List Gate

def start (n : Nat) : Acc := (initStats n false, [])

theorem elim_append_acc (n : Nat) (xs ys : List Gate) (acc : Acc) :
    elim n (xs ++ ys) acc = elim n ys (elim n xs acc) := by
  simp only [elim, List.foldl_append]

theorem elim_cons_acc (n : Nat) (g : Gate) (gs : List Gate) (acc : Acc) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_stat_length (n : Nat) (gs : List Gate) (acc : Acc) :
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [elim]
  | cons g rest ih =>
    rw [elim_cons_acc, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem elimStep_len_le (n : Nat) (acc : Acc) (g : Gate) :
    (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
  exact elim_len n [g] acc

theorem elim_tight_split (n : Nat) (acc : Acc) (pre : List Gate) (q : Gate)
    (post : List Gate) (k : Nat)
    (hstep : (elimStep n (elim n pre acc) q).2.length ≤ (elim n pre acc).2.length + k)
    (htotal : (elim n (pre ++ q :: post) acc).2.length =
      acc.2.length + pre.length + k + post.length) :
    (elim n pre acc).2.length = acc.2.length + pre.length ∧
    (elimStep n (elim n pre acc) q).2.length = (elim n pre acc).2.length + k ∧
    (elim n post (elimStep n (elim n pre acc) q)).2.length =
      (elimStep n (elim n pre acc) q).2.length + post.length := by
  have hpre := elim_len n pre acc
  have hpost := elim_len n post (elimStep n (elim n pre acc) q)
  rw [elim_append_acc, elim_cons_acc] at htotal
  exact ⟨by omega, by omega, by omega⟩

theorem elim_full_step (n : Nat) (acc : Acc) (pre : List Gate) (q : Gate)
    (post : List Gate)
    (htotal : (elim n (pre ++ q :: post) acc).2.length =
      acc.2.length + (pre ++ q :: post).length) :
    (elimStep n (elim n pre acc) q).2.length = (elim n pre acc).2.length + 1 := by
  have hcount : (pre ++ q :: post).length = pre.length + 1 + post.length := by
    simp only [List.length_append, List.length_cons] <;> omega
  rw [hcount] at htotal
  exact (elim_tight_split n acc pre q post 1
    (elimStep_len_le n (elim n pre acc) q) (by simpa [Nat.add_assoc] using htotal)).2.1

theorem fixed_status (n : Nat) (gs : List Gate) :
    (elim n gs (start n)).1.getD n (Stat.const false) = Stat.const false := by
  have hlen : (start n).1.length = n + 1 := by simp [start, initStats]
  rw [elim_getD n n (Stat.const false) gs (start n) (by omega)]
  change ((List.ofFn fun i : Fin n => Stat.wire i) ++ [Stat.const false]).getD n
    (Stat.const false) = Stat.const false
  exact getD_snoc_len _ _ _ _ (by simp)

theorem elimStep_const_read (n k : Nat) (acc : Acc) (g : Gate) (b : Bool)
    (hg : NOk g) (hread : k ∈ g.inputs)
    (hk : acc.1.getD k (Stat.const false) = Stat.const b) :
    (elimStep n acc g).2 = acc.2 := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro he
      simpa using hg.2 he
    · exact ⟨b, List.mem_map.2 ⟨k, hread, hk⟩⟩
  unfold elimStep
  rw [hnone]
  simp

theorem no_const_reads_of_full (n k : Nat) (b : Bool) (gs : List Gate) (acc : Acc)
    (hok : ∀ g ∈ gs, NOk g) (hk : k < acc.1.length)
    (hc : acc.1.getD k (Stat.const false) = Stat.const b)
    (hfull : (elim n gs acc).2.length = acc.2.length + gs.length) :
    ∀ g ∈ gs, k ∉ g.inputs := by
  induction gs generalizing acc with
  | nil => simp
  | cons g rest ih =>
    have hstep := elimStep_len_le n acc g
    have htail := elim_len n rest (elimStep n acc g)
    rw [elim_cons_acc, List.length_cons] at hfull
    have hOne : (elimStep n acc g).2.length = acc.2.length + 1 := by omega
    have hRest : (elim n rest (elimStep n acc g)).2.length =
        (elimStep n acc g).2.length + rest.length := by omega
    have hk' : k < (elimStep n acc g).1.length := by
      simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
      omega
    have hc' : (elimStep n acc g).1.getD k (Stat.const false) = Stat.const b :=
      (elim_getD n k (Stat.const false) [g] acc hk).trans hc
    intro gate hgate hr
    rcases List.mem_cons.1 hgate with he | hmem
    · subst gate
      have hskip := elimStep_const_read n k acc g b (hok g List.mem_cons_self) hr hc
      rw [hskip] at hOne
      omega
    · exact ih (elimStep n acc g)
        (fun gate hgate => hok gate (List.mem_cons_of_mem _ hgate)) hk' hc' hRest gate hmem hr

theorem seven_to_six_reader (n : Nat) (pre : List Gate) (q : Gate) (post : List Gate)
    (hq : NOk q) (hread : n ∈ q.inputs)
    (hseven : (pre ++ q :: post).length = 7)
    (hsix : (elim n (pre ++ q :: post) (start n)).2.length = 6) :
    let before := elim n pre (start n)
    let after := elimStep n before q
    after.2 = before.2 ∧ before.2.length = pre.length ∧
      (elim n post after).2.length = after.2.length + post.length := by
  dsimp only
  have hskip := elimStep_const_read n n (elim n pre (start n)) q false hq hread
    (fixed_status n pre)
  have htotal : (elim n (pre ++ q :: post) (start n)).2.length =
      (start n).2.length + pre.length + 0 + post.length := by
    rw [hsix]
    simp only [List.length_append, List.length_cons] at hseven
    change 6 = 0 + pre.length + 0 + post.length
    omega
  have ht := elim_tight_split n (start n) pre q post 0 (by simp [hskip]) htotal
  exact ⟨hskip, by simpa [start] using ht.1, ht.2.2⟩

theorem seven_to_six_no_other_reads (n : Nat) (pre : List Gate) (q : Gate) (post : List Gate)
    (hok : ∀ g ∈ pre ++ q :: post, NOk g) (hread : n ∈ q.inputs)
    (hseven : (pre ++ q :: post).length = 7)
    (hsix : (elim n (pre ++ q :: post) (start n)).2.length = 6) :
    (∀ g ∈ pre, n ∉ g.inputs) ∧ (∀ g ∈ post, n ∉ g.inputs) := by
  have hq := hok q (List.mem_append.2 (Or.inr List.mem_cons_self))
  obtain ⟨_, hpre, hpost⟩ := seven_to_six_reader n pre q post hq hread hseven hsix
  have hn : n < (start n).1.length := by simp [start, initStats]
  constructor
  · exact no_const_reads_of_full n n false pre (start n)
      (fun g h => hok g (List.mem_append.2 (Or.inl h))) hn
      (by simpa [elim] using fixed_status n []) (by simpa [start] using hpre)
  · have he : elimStep n (elim n pre (start n)) q = elim n (pre ++ [q]) (start n) := by
      rw [elim_append_acc]
      rfl
    rw [he] at hpost
    have hn' : n < (elim n (pre ++ [q]) (start n)).1.length := by
      rw [elim_stat_length]
      omega
    exact no_const_reads_of_full n n false post _ (fun g h =>
      hok g (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h)))) hn'
      (fixed_status n (pre ++ [q])) hpost

private theorem simplify_false_pair_alias (op : GateOp) (m mark : Nat) (other : Stat)
    (hmono : op = .and ∨ op = .or)
    (hw : (simplify op m [Stat.const false, other]).2 = Stat.wire mark ∨
      (simplify op m [other, Stat.const false]).2 = Stat.wire mark) :
    op = .or ∧ other = Stat.wire mark := by
  rcases hmono with rfl | rfl <;> cases other <;>
    simp_all [simplify, simpAnd, simpOr]

theorem false_reader_alias (n k mark : Nat) (acc : Acc) (q : Gate)
    (hmono : q.op = .and ∨ q.op = .or) (hlen : q.inputs.length ≤ 2)
    (hread : k ∈ q.inputs) (hk : acc.1.getD k (Stat.const false) = Stat.const false)
    (hw : (simplify q.op (n + acc.2.length)
      (q.inputs.map fun i => acc.1.getD i (Stat.const false))).2 = Stat.wire mark) :
    q.op = .or ∧ ∃ p, (q.inputs = [k, p] ∨ q.inputs = [p, k]) ∧
      acc.1.getD p (Stat.const false) = Stat.wire mark := by
  rcases q with ⟨op, ins⟩
  change op = .and ∨ op = .or at hmono
  change ins.length ≤ 2 at hlen
  change k ∈ ins at hread
  change (simplify op (n + acc.2.length)
    (ins.map fun i => acc.1.getD i (Stat.const false))).2 = Stat.wire mark at hw
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨z, rest⟩⟩⟩
  · simp at hread
  · have ha : k = a := by simpa using hread
    subst a
    rcases hmono with rfl | rfl <;>
      simp only [List.map_cons, List.map_nil, hk, simplify, simpAnd, simpOr] at hw <;>
      cases hw
  · have hab : k = a ∨ k = b := by simpa using hread
    rcases hab with ha | hb
    · subst a
      have hv : (simplify op (n + acc.2.length)
          [Stat.const false, acc.1.getD b (Stat.const false)]).2 = Stat.wire mark := by
        simpa only [List.map_cons, List.map_nil, hk] using hw
      obtain ⟨hop, hp⟩ := simplify_false_pair_alias _ _ _ _ hmono (Or.inl hv)
      exact ⟨hop, b, Or.inl rfl, hp⟩
    · subst b
      have hv : (simplify op (n + acc.2.length)
          [acc.1.getD a (Stat.const false), Stat.const false]).2 = Stat.wire mark := by
        simpa only [List.map_cons, List.map_nil, hk] using hw
      obtain ⟨hop, hp⟩ := simplify_false_pair_alias _ _ _ _ hmono (Or.inr hv)
      exact ⟨hop, a, Or.inr rfl, hp⟩
  · simp only [List.length_cons] at hlen
    omega

theorem reader_status (n : Nat) (pre : List Gate) (q : Gate) (post : List Gate) :
    let before := elim n pre (start n)
    (elim n (pre ++ q :: post) (start n)).1.getD (n + 1 + pre.length) (Stat.const false) =
      (simplify q.op (n + before.2.length)
        (q.inputs.map fun i => before.1.getD i (Stat.const false))).2 := by
  dsimp only
  rw [elim_append_acc, elim_cons_acc]
  let before := elim n pre (start n)
  have hb : before.1.length = n + 1 + pre.length := by
    dsimp only [before]
    rw [elim_stat_length]
    simp [start, initStats]
  have hpos : n + 1 + pre.length < (elimStep n before q).1.length := by
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega
  rw [elim_getD n (n + 1 + pre.length) (Stat.const false) post
    (elimStep n before q) hpos]
  exact getD_snoc_len _ _ _ _ hb

theorem final_reader_wire_alias (n mark : Nat) (pre : List Gate) (q : Gate) (post : List Gate)
    (hpre : ∀ g ∈ pre, Ok g)
    (hmono : q.op = .and ∨ q.op = .or) (hlen : q.inputs.length ≤ 2)
    (hread : n ∈ q.inputs)
    (hw : (elim n (pre ++ q :: post) (start n)).1.getD (n + 1 + pre.length)
      (Stat.const false) = Stat.wire mark) :
    let before := elim n pre (start n)
    q.op = .or ∧ ∃ p, (q.inputs = [n, p] ∨ q.inputs = [p, n]) ∧
      before.1.getD p (Stat.const false) = Stat.wire mark ∧
      p ≠ n ∧ p < before.1.length ∧ mark < n + before.2.length := by
  dsimp only
  rw [reader_status n pre q post] at hw
  let before := elim n pre (start n)
  obtain ⟨hop, p, hp, halias⟩ := false_reader_alias n n mark before q hmono hlen hread
    (fixed_status n pre) hw
  have hpne : p ≠ n := by
    intro he
    subst p
    rw [show before.1.getD n (Stat.const false) = Stat.const false from fixed_status n pre]
      at halias
    cases halias
  have hpold : p < before.1.length := by
    by_contra hn
    have hd : before.1.getD p (Stat.const false) = Stat.const false :=
      List.getD_eq_default _ _ (by omega)
    rw [hd] at halias
    cases halias
  let y : Fin n → Bool := fun _ => false
  have hi := inv_elim n (List.ofFn y) (by simp) pre (List.ofFn y ++ [false])
    (start n) hpre (inv_init n false y)
  have hv := (hi.2 p).1
  change (before.1.getD p (Stat.const false)).Valid (n + before.2.length) at hv
  rw [halias] at hv
  exact ⟨hop, p, hp, halias, hpne, hpold, hv⟩

end PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader

namespace PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader

open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

private def gateValue (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun j => w.getD j false)

theorem wiresFrom_agree_on (P : ℕ → Prop) (gs : List Gate) :
    (∀ g ∈ gs, ∀ j ∈ g.inputs, P j) →
    ∀ u v : List Bool, u.length = v.length →
      (∀ j, P j → u.getD j false = v.getD j false) →
      ∀ j, P j → (wiresFrom gs u).getD j false = (wiresFrom gs v).getD j false := by
  induction gs with
  | nil => intro _ u v _ h; exact h
  | cons g rest ih =>
    intro hread u v hlen h
    have hargs : (g.inputs.map fun j => u.getD j false) =
        (g.inputs.map fun j => v.getD j false) := by
      apply List.map_congr_left
      intro j hj
      exact h j (hread g List.mem_cons_self j hj)
    have hgate : gateValue g u = gateValue g v := congrArg g.op.eval hargs
    have hnext : ∀ j, P j →
        (u ++ [gateValue g u]).getD j false = (v ++ [gateValue g v]).getD j false := by
      intro j hj
      by_cases he : j = u.length
      · rw [getD_snoc_len u _ _ _ he.symm,
            getD_snoc_len v _ _ _ (hlen.symm.trans he.symm), hgate]
      · have he' : j ≠ v.length := fun e => he (e.trans hlen.symm)
        rw [getD_snoc_ne u _ _ _ he, getD_snoc_ne v _ _ _ he']
        exact h j hj
    exact ih (fun g' hg' => hread g' (List.mem_cons_of_mem _ hg'))
      (u ++ [gateValue g u]) (v ++ [gateValue g v]) (by simp [hlen]) hnext

def readerEval (n : ℕ) (gs : List Gate) (out : ℕ) (b : Bool) (y : Fin n → Bool) : Bool :=
  (wiresFrom gs (List.ofFn y ++ [b])).getD out false

theorem readerEval_eq_snoc (n : ℕ) (gs : List Gate) (out : ℕ) (b : Bool)
    (y : Fin n → Bool) :
    readerEval n gs out b y = (wiresFrom gs (List.ofFn (Fin.snoc y b))).getD out false := by
  simp only [readerEval, ofFn_snoc]

theorem readerEval_fixed (n : ℕ) (gs : List Gate) (b : Bool) (y : Fin n → Bool) :
    readerEval n gs n b y = b := by
  unfold readerEval
  exact (getD_wiresFrom gs (List.ofFn y ++ [b]) n (by simp)).trans
    (getD_snoc_len _ _ _ _ (by simp))

theorem readerEval_agree_off (n out : ℕ) (pre : List Gate) (q : Gate) (post : List Gate)
    (hpre : ∀ g ∈ pre, n ∉ g.inputs)
    (hpost : ∀ g ∈ post, n ∉ g.inputs ∧ n + 1 + pre.length ∉ g.inputs)
    (hn : out ≠ n) (hq : out ≠ n + 1 + pre.length) (y : Fin n → Bool) :
    readerEval n (pre ++ q :: post) out false y =
      readerEval n (pre ++ q :: post) out true y := by
  let r := n + 1 + pre.length
  let bank := fun b : Bool => wiresFrom pre (List.ofFn y ++ [b])
  have hlen (b : Bool) : (bank b).length = r := by
    simp [bank, r, length_wiresFrom]
  have hprefix : ∀ j, j ≠ n → (bank false).getD j false = (bank true).getD j false := by
    refine wiresFrom_agree_on (fun j => j ≠ n) pre ?_
      (List.ofFn y ++ [false]) (List.ofFn y ++ [true]) (by simp) ?_
    · intro g hg j hj he
      exact hpre g hg (he ▸ hj)
    · intro j hj
      have hidx : j ≠ (List.ofFn y).length := by simpa using hj
      rw [getD_snoc_ne (List.ofFn y) false false j hidx,
          getD_snoc_ne (List.ofFn y) true false j hidx]
  have hnext : ∀ j, j ≠ n ∧ j ≠ r →
      (bank false ++ [gateValue q (bank false)]).getD j false =
        (bank true ++ [gateValue q (bank true)]).getD j false := by
    intro j hj
    have hlow : j ≠ (bank false).length := fun e => hj.2 (e.trans (hlen false))
    have hhigh : j ≠ (bank true).length := fun e => hj.2 (e.trans (hlen true))
    rw [getD_snoc_ne (bank false) _ _ _ hlow, getD_snoc_ne (bank true) _ _ _ hhigh]
    exact hprefix j hj.1
  unfold readerEval
  rw [wiresFrom_append pre (q :: post) (List.ofFn y ++ [false]),
      wiresFrom_append pre (q :: post) (List.ofFn y ++ [true])]
  refine wiresFrom_agree_on (fun j => j ≠ n ∧ j ≠ r) post ?_
    (bank false ++ [gateValue q (bank false)])
    (bank true ++ [gateValue q (bank true)]) (by simp [hlen]) hnext out ⟨hn, hq⟩
  intro g hg j hj
  exact ⟨fun e => (hpost g hg).1 (e ▸ hj), fun e => (hpost g hg).2 (show r ∈ g.inputs from e ▸ hj)⟩

theorem sole_skip_wire (n out : ℕ) (pre : List Gate) (q : Gate) (post : List Gate)
    (hok : ∀ g ∈ pre ++ q :: post, NOk g)
    (hpre : (elim n pre (start n)).2.length = pre.length)
    (hpost : let after := elimStep n (elim n pre (start n)) q
      (elim n post after).2.length = after.2.length + post.length)
    (hlow : ∃ y y', readerEval n (pre ++ q :: post) out false y ≠
      readerEval n (pre ++ q :: post) out false y')
    (hdep : ∃ y, readerEval n (pre ++ q :: post) out false y ≠
      readerEval n (pre ++ q :: post) out true y) :
    ∃ mark, (elim n (pre ++ q :: post) (start n)).1.getD (n + 1 + pre.length)
      (Stat.const false) = Stat.wire mark := by
  let gs := pre ++ q :: post
  let r := n + 1 + pre.length
  let before := elim n pre (start n)
  let after := elimStep n before q
  have hokpre : ∀ g ∈ pre, NOk g :=
    fun g hg => hok g (List.mem_append.2 (Or.inl hg))
  have hokpost : ∀ g ∈ post, NOk g :=
    fun g hg => hok g (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hg)))
  have hstart : n < (start n).1.length := by simp [start, initStats]
  have hbefore : before.1.length = r := by
    change (elim n pre (start n)).1.length = _
    rw [elim_stat_length]
    simp [start, initStats, r]
  have hnBefore : n < before.1.length := by
    rw [hbefore]
    dsimp only [r] <;> omega
  have hafter : after.1.length = r + 1 := by
    dsimp only [after, elimStep]
    simp [hbefore]
  have hnAfter : n < after.1.length := by
    rw [hafter]
    dsimp only [r] <;> omega
  have hrAfter : r < after.1.length := by simp [hafter]
  have hnStat : after.1.getD n (Stat.const false) = Stat.const false :=
    (elim_getD n n (Stat.const false) [q] before hnBefore).trans (fixed_status n pre)
  have hnoPre : ∀ g ∈ pre, n ∉ g.inputs :=
    no_const_reads_of_full n n false pre (start n) hokpre hstart
      (by simpa [elim] using fixed_status n []) (by simpa [start] using hpre)
  have hnoPost : ∀ g ∈ post, n ∉ g.inputs :=
    no_const_reads_of_full n n false post after hokpost hnAfter hnStat hpost
  change ∃ mark, (elim n gs (start n)).1.getD r (Stat.const false) = Stat.wire mark
  cases hs : (elim n gs (start n)).1.getD r (Stat.const false) with
  | wire mark => exact ⟨mark, rfl⟩
  | const c =>
    have hkeep : (elim n gs (start n)).1.getD r (Stat.const false) =
        after.1.getD r (Stat.const false) := by
      change (elim n (pre ++ q :: post) (start n)).1.getD r (Stat.const false) = _
      rw [elim_append_acc, elim_cons_acc]
      exact elim_getD n r (Stat.const false) post after hrAfter
    have hc : after.1.getD r (Stat.const false) = Stat.const c := hkeep.symm.trans hs
    have hnoReader := no_const_reads_of_full n r c post after hokpost hrAfter hc hpost
    have hnOut : out ≠ n := by
      intro he
      obtain ⟨y, y', hy⟩ := hlow
      apply hy
      rw [he, readerEval_fixed, readerEval_fixed]
    have hconst (y : Fin n → Bool) : readerEval n gs r false y = c := by
      have hi := inv_elim n (List.ofFn y) (by simp) gs (List.ofFn y ++ [false]) (start n)
        (fun g hg => (hok g hg).1) (inv_init n false y)
      have hv := (hi.2 r).2
      rw [hs] at hv
      exact hv.symm
    have hrOut : out ≠ r := by
      intro he
      obtain ⟨y, y', hy⟩ := hlow
      apply hy
      change readerEval n gs out false y = readerEval n gs out false y'
      rw [he, hconst y, hconst y']
    obtain ⟨y, hy⟩ := hdep
    exact (hy (readerEval_agree_off n out pre q post hnoPre
      (fun g hg => ⟨hnoPost g hg, hnoReader g hg⟩) hnOut hrOut y)).elim

theorem seven_to_six_reader_wire (n out : ℕ) (pre : List Gate) (q : Gate) (post : List Gate)
    (hok : ∀ g ∈ pre ++ q :: post, NOk g) (hread : n ∈ q.inputs)
    (hseven : (pre ++ q :: post).length = 7)
    (hsix : (elim n (pre ++ q :: post) (start n)).2.length = 6)
    (hlow : ∃ y y', readerEval n (pre ++ q :: post) out false y ≠
      readerEval n (pre ++ q :: post) out false y')
    (hdep : ∃ y, readerEval n (pre ++ q :: post) out false y ≠
      readerEval n (pre ++ q :: post) out true y) :
    ∃ mark, (elim n (pre ++ q :: post) (start n)).1.getD (n + 1 + pre.length)
      (Stat.const false) = Stat.wire mark := by
  have hq := hok q (List.mem_append.2 (Or.inr List.mem_cons_self))
  obtain ⟨_, hpre, hpost⟩ := seven_to_six_reader n pre q post hq hread hseven hsix
  exact sole_skip_wire n out pre q post hok hpre hpost hlow hdep

theorem readerEval_true_at_or (n : ℕ) (pre : List Gate) (q : Gate) (post : List Gate)
    (hop : q.op = .or) (p : ℕ) (hp : q.inputs = [n, p] ∨ q.inputs = [p, n])
    (y : Fin n → Bool) :
    readerEval n (pre ++ q :: post) (n + 1 + pre.length) true y = true := by
  let bank := wiresFrom pre (List.ofFn y ++ [true])
  have hlen : bank.length = n + 1 + pre.length := by
    simp [bank, length_wiresFrom]
  have hn : bank.getD n false = true := readerEval_fixed n pre true y
  unfold readerEval
  rw [wiresFrom_append]
  change (wiresFrom post (bank ++ [gateValue q bank])).getD (n + 1 + pre.length) false = true
  have hpos : n + 1 + pre.length < (bank ++ [gateValue q bank]).length := by
    simp [hlen]
  rw [getD_wiresFrom post _ _ hpos, getD_snoc_len bank _ _ _ hlen]
  simp only [List.getD_eq_getElem?_getD] at hn
  rcases hp with hi | hi <;> simp [gateValue, hop, hi, GateOp.eval, hn]

theorem reader_wire_ne_output (n out mark : ℕ) (pre : List Gate) (q : Gate) (post : List Gate)
    (hpre : ∀ g ∈ pre, Ok g) (hmono : q.op = .and ∨ q.op = .or)
    (hlen : q.inputs.length ≤ 2) (hread : n ∈ q.inputs)
    (hw : (elim n (pre ++ q :: post) (start n)).1.getD (n + 1 + pre.length)
      (Stat.const false) = Stat.wire mark)
    (hhigh : ∃ y y', readerEval n (pre ++ q :: post) out true y ≠
      readerEval n (pre ++ q :: post) out true y') :
    out ≠ n + 1 + pre.length := by
  obtain ⟨hop, p, hp, _, _, _, _⟩ :=
    final_reader_wire_alias n mark pre q post hpre hmono hlen hread hw
  intro he
  obtain ⟨y, y', hy⟩ := hhigh
  apply hy
  rw [he, readerEval_true_at_or n pre q post hop p hp y,
    readerEval_true_at_or n pre q post hop p hp y']

end PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader

namespace PEqualNP.Outside.V_meta_71225__k9_aux.EndpointCut

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def table (r : Nat) : Bool := (67583 : Nat).testBit r

section Endpoints
private def Weak (a b : Bool) : Prop := a = true → b = true
private def Rises (r h : ℕ) : Prop := ∀ i < 5, Weak (r.testBit i) (h.testBit i)

private theorem rise_of_land {r h : ℕ} (he : (r &&& h) = r) : Rises r h := by
  intro i _ hi
  have hb := congrArg (fun x : ℕ => x.testBit i) he
  change (r &&& h).testBit i = r.testBit i at hb
  rw [Nat.testBit_and, hi] at hb
  simpa using hb

private theorem rise_from_zero (r : ℕ) : Rises 0 r := by
  intro i _ hi
  simp only [Nat.zero_testBit] at hi
  cases hi

private theorem rise_to_top (r : ℕ) : Rises r 31 := by
  have hb : ∀ i : Fin 5, (31 : ℕ).testBit i.val = true := by decide
  intro i hi _
  exact hb ⟨i, hi⟩

private theorem source_mono {M : Model} {r h j : ℕ} (hin : Rises r h)
    (hw : ∀ i < j, Weak (M.w i r) (M.w i h)) (k : ℕ) :
    Weak (M.sv 5 j k r) (M.sv 5 j k h) := by
  by_cases hinput : k < 5
  · simpa only [Model.sv, if_pos hinput] using hin k hinput
  by_cases hgate : k < 5 + j
  · simpa only [Model.sv, if_neg hinput, if_pos hgate] using hw (k - 5) (by omega)
  · simp [Model.sv, hinput, hgate, Weak]

private theorem gate_mono {op : ℕ} {a a' b b' : Bool} (hn : op ≠ 3)
    (ha : Weak a a') (hb : Weak b b') :
    Weak (gfun op a b) (gfun op a' b') := by
  by_cases h0 : op = 0
  · subst op
    cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [gfun, Weak]
  by_cases h1 : op = 1
  · subst op
    cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [gfun, Weak]
  · simp [gfun, h0, h1, hn, Weak]

variable {rows : List ℕ} {M : Model}

private theorem output_mono (hv : Valid 5 8 table (· ∈ rows) M)
    {r h : ℕ} (hr : r ∈ rows) (hh : h ∈ rows) (hin : Rises r h)
    (hnot : ∀ i < 8, M.op i = 3 → Weak (M.w i r) (M.w i h)) :
    Weak (table r) (table h) := by
  have hw : ∀ j ≤ 8, ∀ i < j, Weak (M.w i r) (M.w i h) := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      by_cases hij : i < j
      · exact ih (by omega) i hij
      have e : i = j := by omega
      subst i
      have hjs : j < 8 := by omega
      by_cases hn : M.op j = 3
      · exact hnot j hjs hn
      · rw [hv.w_eq j hjs r hr, hv.w_eq j hjs h hh]
        exact gate_mono hn (source_mono hin (ih (by omega)) (M.s1 j))
          (source_mono hin (ih (by omega)) (M.s2 j))
  simpa only [hv.out_eq r hr, hv.out_eq h hh] using
    source_mono hin (hw 8 (Nat.le_refl 8)) M.so

private theorem not_falls (hv : Valid 5 8 table (· ∈ rows) M)
    {r h : ℕ} (hr : r ∈ rows) (hh : h ∈ rows) (hin : Rises r h)
    (hfr : table r = true) (hfh : table h = false) :
    ∃ i < 8, M.op i = 3 ∧ M.w i r = true ∧ M.w i h = false := by
  classical
  by_contra hn
  have hm := output_mono hv hr hh hin (by
    intro i hi hop hwr
    cases hwh : M.w i h
    · exact False.elim (hn ⟨i, hi, hop, hwr, hwh⟩)
    · rfl)
  exact Bool.false_ne_true (hfh.symm.trans (hm hfr))

theorem unique_not_value (hv : Valid 5 8 table (· ∈ rows) M)
    (hzero : 0 ∈ rows) (htop : 31 ∈ rows) {r j : ℕ} (hr : r ∈ rows)
    (hu : ∀ i < 8, M.op i = 3 → i = j) : M.w j r = table r := by
  cases hg : table r with
  | false =>
    cases hw : M.w j r with
    | false => rfl
    | true =>
      have hm := output_mono hv hzero hr (rise_from_zero r) (by
        intro i hi hop
        rw [hu i hi hop]
        intro _
        exact hw)
      exact False.elim (Bool.false_ne_true (hg.symm.trans (hm (by decide))))
  | true =>
    cases hw : M.w j r with
    | true => rfl
    | false =>
      have hm := output_mono hv hr htop (rise_to_top r) (by
        intro i hi hop
        rw [hu i hi hop]
        simp [Weak, hw])
      have hb : table 31 = false := by decide
      exact False.elim (Bool.false_ne_true (hb.symm.trans (hm hg)))

end Endpoints

section ModelCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

local instance : DecidableEq GateOp := lineDegreeGateOpDecEq

private def modelGate (M : Model) (j : ℕ) : Gate :=
  if M.op j = 0 then ⟨.and, [M.s1 j, M.s2 j]⟩
  else if M.op j = 1 then ⟨.or, [M.s1 j, M.s2 j]⟩
  else if M.op j = 3 then ⟨.not, [M.s1 j]⟩
  else ⟨.and, []⟩

def modelCircuit (M : Model) : Circuit :=
  ⟨(List.range 8).map (modelGate M), M.so⟩

private theorem modelCircuit_length (M : Model) : (modelCircuit M).gates.length = 8 := by
  simp [modelCircuit]

theorem modelCircuit_size (M : Model) : (modelCircuit M).size = 8 :=
  modelCircuit_length M

theorem modelCircuit_fanInTwo (M : Model) : FanInTwo (modelCircuit M) := by
  intro gate hgate
  change gate ∈ (List.range 8).map (modelGate M) at hgate
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hgate
  unfold modelGate
  split_ifs <;> simp [Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem modelCircuit_gateAt (M : Model) {j : ℕ} (hj : j < 8) :
    gateAt (modelCircuit M) j = modelGate M j := by
  have hj' : j < (modelCircuit M).gates.length := by rwa [modelCircuit_length]
  rw [gateAt, List.getD_eq_getElem _ _ hj']
  simp only [modelCircuit, List.getElem_map, List.getElem_range]

private theorem modelGate_eval (M : Model) (j : ℕ) (read : ℕ → Bool) :
    (modelGate M j).op.eval ((modelGate M j).inputs.map read) =
      gfun (M.op j) (read (M.s1 j)) (read (M.s2 j)) := by
  simp only [modelGate, gfun]
  split_ifs <;> simp [GateOp.eval]

private theorem modelSource_eq {M : Model} {r j : ℕ}
    (hprev : ∀ i < j, ((modelCircuit M).wires (xr 5 r)).getD (5 + i) false = M.w i r)
    (k : ℕ) :
    (if k < 5 + j then ((modelCircuit M).wires (xr 5 r)).getD k false else false) =
      M.sv 5 j k r := by
  by_cases hin : k < 5
  · rw [if_pos (show k < 5 + j by omega), Model.sv, if_pos hin, wires_eq,
      getD_wiresFrom _ _ _ (by rwa [xr_length]), xr_getD 5 r k hin]
  · by_cases hgate : k < 5 + j
    · rw [if_pos hgate, Model.sv, if_neg hin, if_pos hgate]
      have hidx : 5 + (k - 5) = k := by omega
      simpa only [hidx] using hprev (k - 5) (by omega)
    · simp [Model.sv, hin, hgate]

variable {M : Model} {g : ℕ → Bool}

theorem modelCircuit_wire (hv : Valid 5 8 g (fun r => r < 32) M) (r : ℕ) (hr : r < 32) :
    ∀ j < 8, ((modelCircuit M).wires (xr 5 r)).getD (5 + j) false = M.w j r := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hj' : j < (modelCircuit M).gates.length := by rwa [modelCircuit_length]
    obtain ⟨hwire, hprefix⟩ := wire_gate (modelCircuit M) (xr 5 r) j hj'
    rw [xr_length] at hwire hprefix
    have hread : ∀ k,
        (wiresFrom ((modelCircuit M).gates.take j) (xr 5 r)).getD k false = M.sv 5 j k r :=
      fun k => (hprefix k).trans
        (modelSource_eq (M := M) (r := r) (j := j) (fun i hi => ih i hi (by omega)) k)
    rw [hwire, modelCircuit_gateAt M hj, hv.w_eq j hj r hr]
    simp only [hread, modelGate_eval]

theorem modelCircuit_eval_row (hv : Valid 5 8 g (fun r => r < 32) M)
    (r : ℕ) (hr : r < 32) : (modelCircuit M).eval (xr 5 r) = g r := by
  change ((modelCircuit M).wires (xr 5 r)).getD M.so false = g r
  have hout := modelSource_eq (j := 8) (modelCircuit_wire hv r hr) M.so
  rw [hv.out_eq r hr] at hout
  by_cases ho : M.so < 5 + 8
  · simpa only [if_pos ho] using hout
  · rw [List.getD_eq_default _ _ (by rw [wires_length, xr_length, modelCircuit_length]; omega)]
    simpa only [if_neg ho] using hout

private theorem modelRowBits : ∀ x : Fin 5 → Bool,
    tableIndex x < 32 ∧ ∀ i : Fin 5, (tableIndex x).testBit i.val = x i := by
  decide +kernel

theorem modelCircuit_eval (hv : Valid 5 8 g (fun r => r < 32) M) (x : Fin 5 → Bool) :
    (modelCircuit M).eval (List.ofFn x) = g (tableIndex x) := by
  obtain ⟨hr, hbits⟩ := modelRowBits x
  have hx : xr 5 (tableIndex x) = List.ofFn x :=
    congrArg (fun f : Fin 5 → Bool => List.ofFn f) (funext hbits)
  rw [← hx]
  exact modelCircuit_eval_row hv _ hr

theorem modelCircuit_eval_list (hv : Valid 5 8 g (fun r => r < 32) M)
    (xs : List Bool) (hxs : xs.length = 5) :
    (modelCircuit M).eval xs = g (tableIndex (fun i : Fin 5 => xs.getD i.val false)) := by
  have hx : List.ofFn (fun i : Fin 5 => xs.getD i.val false) = xs := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hxs.symm
    · intro i _ hi
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi]
  simpa only [hx] using modelCircuit_eval hv (fun i : Fin 5 => xs.getD i.val false)

theorem modelCircuit_notCount (M : Model) :
    PEqualNP.NotBracket.notCount (modelCircuit M) =
      ((List.range 8).filter (fun j => decide (M.op j = 3))).length := by
  have hpred : (fun gate : Gate => decide (gate.op = GateOp.not)) ∘ modelGate M =
      (fun j => decide (M.op j = 3)) := by
    funext j
    change decide ((modelGate M j).op = GateOp.not) = decide (M.op j = 3)
    unfold modelGate
    split_ifs <;> simp_all
  simp only [PEqualNP.NotBracket.notCount, modelCircuit, List.filter_map, hpred, List.length_map]

theorem modelCircuit_two_le_notCount (M : Model) {j k : ℕ}
    (hj : j < 8) (hk : k < 8) (hjk : j ≠ k) (hjop : M.op j = 3) (hkop : M.op k = 3) :
    2 ≤ PEqualNP.NotBracket.notCount (modelCircuit M) := by
  let slots := (List.range 8).filter (fun i => decide (M.op i = 3))
  have hjmem : j ∈ slots.toFinset := by
    simp [slots, List.mem_toFinset, List.mem_filter, hj, hjop]
  have hkmem : k ∈ slots.toFinset := by
    simp [slots, List.mem_toFinset, List.mem_filter, hk, hkop]
  have hsub : ({j, k} : Finset ℕ) ⊆ slots.toFinset := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hjmem
    · exact hkmem
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hjk] at hcard
  rw [modelCircuit_notCount]
  exact hcard.trans (List.toFinset_card_le slots)

theorem modelNeedsNot (hv : Valid 5 8 table (· < 32) M) :
    ∃ j < 8, M.op j = 3 := by
  have hlist : Valid 5 8 table (· ∈ List.range 32) M := by
    simpa only [List.mem_range] using hv
  obtain ⟨j, hj, hop, _, _⟩ :=
    not_falls hlist (r := 0) (h := 31) (by decide) (by decide)
      (rise_from_zero 31) (by decide) (by decide)
  exact ⟨j, hj, hop⟩

theorem beforeUniqueNot (hv : Valid 5 8 table (· < 32) M) {j : Nat}
    (hj : j < 8) (hop : M.op j = 3) (uniq : ∀ i < 8, M.op i = 3 → i = j) :
    ∃ C : Circuit,
      C.size ≤ 7 ∧
      (∀ gate ∈ C.gates, (gate.op = GateOp.and ∨ gate.op = GateOp.or) ∧ gate.inputs.length ≤ 2) ∧
      ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = !(table (tableIndex x)) := by
  let C : Circuit := ⟨(List.range j).map (modelGate M), M.s1 j⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · have hsize : C.size = j := by simp [C, Circuit.size]
    omega
  · intro gate hgate
    change gate ∈ (List.range j).map (modelGate M) at hgate
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hgate
    have hlt : i < j := List.mem_range.mp hi
    have hn : M.op i ≠ 3 := by
      intro h
      exact (Nat.ne_of_lt hlt) (uniq i (by omega) h)
    unfold modelGate
    split_ifs <;> simp_all
  · intro x
    obtain ⟨hr, hbits⟩ := modelRowBits x
    let r := tableIndex x
    have hx : xr 5 r = List.ofFn x :=
      congrArg (fun f : Fin 5 → Bool => List.ofFn f) (funext hbits)
    rw [← hx]
    have ht : C.gates = (modelCircuit M).gates.take j := by
      change (List.range j).map (modelGate M) = ((List.range 8).map (modelGate M)).take j
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega : j ≤ 8)]
    have hj' : j < (modelCircuit M).gates.length := by rwa [modelCircuit_length]
    obtain ⟨_, hprefix⟩ := wire_gate (modelCircuit M) (xr 5 r) j hj'
    rw [xr_length] at hprefix
    have hval : (wiresFrom (C.gates) (xr 5 r)).getD (M.s1 j) false = M.sv 5 j (M.s1 j) r := by
      rw [ht]
      exact (hprefix (M.s1 j)).trans
        (modelSource_eq (M := M) (r := r) (j := j)
          (fun i hi => modelCircuit_wire hv r hr i (by omega)) (M.s1 j))
    have hlist : Valid 5 8 table (· ∈ List.range 32) M := by
      simpa only [List.mem_range] using hv
    have htable := unique_not_value (j := j) hlist (by decide) (by decide)
      (List.mem_range.mpr hr) uniq
    have hinv : M.w j r = !(M.sv 5 j (M.s1 j) r) := by
      rw [hv.w_eq j hj r hr, hop]
      rfl
    change (wiresFrom (C.gates) (xr 5 r)).getD (M.s1 j) false = !(table r)
    rw [hval, ← htable, hinv]
    simp

end ModelCircuit

end PEqualNP.Outside.V_meta_71225__k9_aux.EndpointCut

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Signed

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

local instance : DecidableEq GateOp := lineDegreeGateOpDecEq

def full : Nat := 2 ^ 16 - 1
def compl (w : Nat) : Nat := w ^^^ full
def roots : List Nat := [43690, 52428, 61680, 65280]
def target : Nat := 383
def fn4 (x : Fin 4 → Bool) : Bool := target.testBit (tableIndex x)

def Avail (bank : List Nat) (w : Nat) : Prop :=
  w = 0 ∨ w = full ∨ ∃ v ∈ bank, w = v ∨ w = compl v

def availB (bank : List Nat) (w : Nat) : Bool :=
  (w == 0) || (w == full) || bank.any (fun v => (w == v) || (w == compl v))

theorem availB_iff (bank : List Nat) (w : Nat) :
    availB bank w = true ↔ Avail bank w := by
  simp [availB, Avail, or_assoc]

inductive Reach : Nat → List Nat → Prop
  | start : Reach 0 roots
  | stepAnd {p bank a b} : Reach p bank → Avail bank a → Avail bank b →
      Reach (p + 1) ((a &&& b) :: bank)

def Reaches (budget w : Nat) : Prop :=
  ∃ p bank, p ≤ budget ∧ Reach p bank ∧ Avail bank w

theorem Reaches.mono {s t w : Nat} (h : Reaches s w) (hst : s ≤ t) : Reaches t w := by
  obtain ⟨p, bank, hp, hr, hw⟩ := h
  exact ⟨p, bank, hp.trans hst, hr, hw⟩

theorem full_bit (r : Nat) : full.testBit r = decide (r < 16) := by
  rw [full, Nat.testBit_two_pow_sub_one]

private theorem compl_invol (w : Nat) : compl (compl w) = w := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [compl, Nat.testBit_xor]
  cases w.testBit r <;> cases full.testBit r <;> rfl

private theorem compl_zero : compl 0 = full := by decide
private theorem compl_full : compl full = 0 := by decide

theorem avail_mem {bank : List Nat} {w : Nat} (h : w ∈ bank) : Avail bank w :=
  Or.inr (Or.inr ⟨w, h, Or.inl rfl⟩)

theorem avail_cons {bank : List Nat} {z w : Nat} (h : Avail bank w) : Avail (z :: bank) w := by
  rcases h with h | h | ⟨v, hv, hw⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨v, List.mem_cons_of_mem _ hv, hw⟩)

theorem avail_compl {bank : List Nat} {w : Nat} (h : Avail bank w) : Avail bank (compl w) := by
  rcases h with rfl | rfl | ⟨v, hv, e | e⟩
  · exact Or.inr (Or.inl compl_zero)
  · exact Or.inl compl_full
  · exact Or.inr (Or.inr ⟨v, hv, Or.inr (congrArg compl e)⟩)
  · exact Or.inr (Or.inr ⟨v, hv, Or.inl ((congrArg compl e).trans (compl_invol v))⟩)

theorem compl_bit {r : Nat} (hr : r < 16) (w : Nat) :
    (compl w).testBit r = !(w.testBit r) := by
  simp only [compl, Nat.testBit_xor, full_bit, hr, decide_true, Bool.xor_true]

def orMask (a b : Nat) : Nat := compl (compl a &&& compl b)

theorem orMask_bit {r : Nat} (hr : r < 16) (a b : Nat) :
    (orMask a b).testBit r = (a.testBit r || b.testBit r) := by
  simp only [orMask, compl_bit hr, Nat.testBit_and]
  cases a.testBit r <;> cases b.testBit r <;> rfl

private def Fits (w : Nat) : Prop := w &&& full = w

private theorem fits_and {a b : Nat} (ha : Fits a) : Fits (a &&& b) := by
  change a &&& full = a at ha
  change (a &&& b) &&& full = a &&& b
  apply Nat.eq_of_testBit_eq
  intro r
  have hb := congrArg (fun w : Nat => w.testBit r) ha
  simp only [Nat.testBit_and] at hb ⊢
  cases h₁ : a.testBit r <;> cases h₂ : b.testBit r <;> cases h₃ : full.testBit r <;> simp_all

private theorem fits_compl {a : Nat} (ha : Fits a) : Fits (compl a) := by
  change a &&& full = a at ha
  change compl a &&& full = compl a
  apply Nat.eq_of_testBit_eq
  intro r
  have hb := congrArg (fun w : Nat => w.testBit r) ha
  simp only [compl, Nat.testBit_and, Nat.testBit_xor] at hb ⊢
  cases h₁ : a.testBit r <;> cases h₂ : full.testBit r <;> simp_all

private theorem fits_zero : Fits 0 := by
  unfold Fits
  decide

private theorem fits_full : Fits full := by
  unfold Fits
  decide

private theorem fits_avail {bank : List Nat}
    (hbank : ∀ v ∈ bank, Fits v) {w : Nat} (hw : Avail bank w) : Fits w := by
  rcases hw with rfl | rfl | ⟨v, hv, e | e⟩
  · exact fits_zero
  · exact fits_full
  · rw [e]; exact hbank v hv
  · rw [e]; exact fits_compl (hbank v hv)

private theorem roots_fit : ∀ v ∈ roots, Fits v := by
  intro v hv
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> unfold Fits <;> decide

private theorem reach_fits {p : Nat} {bank : List Nat} (h : Reach p bank) :
    ∀ v ∈ bank, Fits v := by
  induction h with
  | start => exact roots_fit
  | stepAnd hr ha hb ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact fits_and (fits_avail ih ha)
    · exact ih v hv

def evalMask (op : GateOp) (args : List Nat) : Nat :=
  match op, args with
  | .and, [] => full
  | .and, [a] => a
  | .and, a :: b :: _ => a &&& b
  | .or, [] => 0
  | .or, [a] => a
  | .or, a :: b :: _ => orMask a b
  | .not, [] => full
  | .not, a :: _ => compl a
  | _, _ => 0

def gateMask (w : List Nat) (g : Gate) : Nat :=
  evalMask g.op (g.inputs.map fun i => w.getD i 0)

def exec (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun w g => w ++ [gateMask w g]) w

private theorem getD_map_bit (w : List Nat) (r i : Nat) :
    (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? with
  | none => simp
  | some v => rfl

private theorem evalMask_bit (op : GateOp) (args : List Nat) {r : Nat}
    (hr : r < 16) (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : args.length ≤ 2) :
    (evalMask op args).testBit r = op.eval (args.map (·.testBit r)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
    · simp [evalMask, GateOp.eval, full_bit, hr]
    · simp [evalMask, GateOp.eval]
    · simp [evalMask, GateOp.eval, Nat.testBit_and]
    · simp only [List.length_cons] at hlen
      omega
  · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
    · simp [evalMask, GateOp.eval]
    · simp [evalMask, GateOp.eval]
    · simp [evalMask, GateOp.eval, orMask_bit hr]
    · simp only [List.length_cons] at hlen
      omega
  · cases args with
    | nil => simp [evalMask, GateOp.eval, full_bit, hr]
    | cons a tail => simp [evalMask, GateOp.eval, compl_bit hr]

theorem gateMask_bit (w : List Nat) (g : Gate) {r : Nat} (hr : r < 16)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    (gateMask w g).testBit r =
      g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  unfold gateMask
  rw [evalMask_bit g.op (g.inputs.map fun i => w.getD i 0) hr hop
    (by simpa only [List.length_map] using hlen)]
  simp only [List.map_map, Function.comp_def, getD_map_bit]

theorem exec_bit (gs : List Gate) (w : List Nat) {r : Nat} (hr : r < 16)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    (exec gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)])
        (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [exec, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    have hg := hfan g List.mem_cons_self
    simp [gateMask_bit w g hr hg.1 hg.2]

def gateCharge : GateOp → Nat
  | .and => 1
  | .or => 1
  | _ => 0

def binaryCount : List Gate → Nat
  | [] => 0
  | g :: gs => gateCharge g.op + binaryCount gs

private theorem binaryCount_add_filter (gs : List Gate)
    (hops : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    binaryCount gs + (gs.filter fun g => decide (g.op = GateOp.not)).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have he := ih (fun g' hg' => hops g' (List.mem_cons_of_mem _ hg'))
    have hg := hops g List.mem_cons_self
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hg | hg | hg <;>
      simp [binaryCount, gateCharge, hg] <;> omega

theorem binaryCount_add_notCount (C : Circuit) (hfan : FanInTwo C) :
    binaryCount C.gates + PEqualNP.NotBracket.notCount C = C.size := by
  exact binaryCount_add_filter C.gates (fun g hg => (hfan g hg).1)

theorem binaryCount_le_four_of_twoNot (C : Circuit) (hfan : FanInTwo C)
    (hs : C.size ≤ 6) (hn : 2 ≤ PEqualNP.NotBracket.notCount C) :
    binaryCount C.gates ≤ 4 := by
  have h := binaryCount_add_notCount C hfan
  omega

private theorem avail_getD {bank w : List Nat} (h : ∀ v ∈ w, Avail bank v) (i : Nat) :
    Avail bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · apply h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Or.inl rfl

private theorem evalMask_reach {p : Nat} {bank : List Nat} (h : Reach p bank)
    (op : GateOp) (args : List Nat)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : args.length ≤ 2) (ha : ∀ a ∈ args, Avail bank a) :
    ∃ q bank', q ≤ p + gateCharge op ∧ Reach q bank' ∧
      (∀ a, Avail bank a → Avail bank' a) ∧ Avail bank' (evalMask op args) := by
  have keep {z : Nat} (hz : Avail bank z) :
      ∃ q bank', q ≤ p + gateCharge op ∧ Reach q bank' ∧
        (∀ a, Avail bank a → Avail bank' a) ∧ Avail bank' z :=
    ⟨p, bank, Nat.le_add_right _ _, h, fun _ hv => hv, hz⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
    · exact keep (Or.inr (Or.inl rfl) : Avail bank full)
    · exact keep (ha a (by simp))
    · exact ⟨p + 1, (a &&& b) :: bank, le_rfl,
        Reach.stepAnd h (ha a (by simp)) (ha b (by simp)),
        fun _ hv => avail_cons hv, avail_mem List.mem_cons_self⟩
    · simp only [List.length_cons] at hlen
      omega
  · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
    · exact keep (Or.inl rfl : Avail bank 0)
    · exact keep (ha a (by simp))
    · have hh := Reach.stepAnd h (avail_compl (ha a (by simp))) (avail_compl (ha b (by simp)))
      exact ⟨p + 1, _, le_rfl, hh, fun _ hv => avail_cons hv,
        avail_compl (avail_mem List.mem_cons_self)⟩
    · simp only [List.length_cons] at hlen
      omega
  · cases args with
    | nil => exact keep (Or.inr (Or.inl rfl) : Avail bank full)
    | cons a tail => exact keep (avail_compl (ha a (by simp)))

theorem exec_reach (gs : List Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), Reach p bank → (∀ v ∈ w, Avail bank v) →
      ∃ q bank', q ≤ p + binaryCount gs ∧ Reach q bank' ∧
        ∀ v ∈ exec gs w, Avail bank' v := by
  induction gs with
  | nil =>
    intro p w bank hr hw
    exact ⟨p, bank, by simp [binaryCount], hr, hw⟩
  | cons g gs ih =>
    intro p w bank hr hw
    have hg := hfan g List.mem_cons_self
    obtain ⟨q, bank', hq, hr', hkeep, hout⟩ :=
      evalMask_reach hr g.op (g.inputs.map fun i => w.getD i 0) hg.1
        (by simpa only [List.length_map] using hg.2) (by
          intro a ha
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
          exact avail_getD hw i)
    have hw' : ∀ v ∈ w ++ [gateMask w g], Avail bank' v := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hkeep v (hw v hv)
      · rw [List.mem_singleton.1 hv]
        exact hout
    obtain ⟨s, bank'', hs, hr'', hw''⟩ :=
      ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) q _ bank' hr' hw'
    refine ⟨s, bank'', ?_, hr'', hw''⟩
    simp only [binaryCount]
    omega

def row (r : Fin 16) : Fin 4 → Bool := fun i => r.val.testBit i.val

private theorem roots_bits : ∀ r : Fin 16, roots.map (·.testBit r.val) = List.ofFn (row r) := by
  decide +kernel

private theorem tableIndex_row : ∀ r : Fin 16, tableIndex (row r) = r.val := by
  decide +kernel

theorem reaches_table_of_circuit {C : Circuit} (hfan : FanInTwo C) (T : Nat)
    (he : ∀ r : Fin 16, C.eval (List.ofFn (row r)) = T.testBit r.val) :
    Reaches (binaryCount C.gates) (T &&& full) := by
  obtain ⟨q, bank, hq, hr, hw⟩ :=
    exec_reach C.gates hfan 0 roots roots Reach.start (fun _ hv => avail_mem hv)
  have ha := avail_getD hw C.output
  have hfit : (exec C.gates roots).getD C.output 0 &&& full =
      (exec C.gates roots).getD C.output 0 :=
    fits_avail (reach_fits hr) ha
  have hout : (exec C.gates roots).getD C.output 0 = T &&& full := by
    calc
      _ = (exec C.gates roots).getD C.output 0 &&& full := hfit.symm
      _ = T &&& full := by
        apply Nat.eq_of_testBit_eq
        intro r
        rw [Nat.testBit_and, Nat.testBit_and, full_bit]
        by_cases hlt : r < 16
        · simp only [hlt, decide_true, Bool.and_true]
          have hh := congrArg (fun l : List Bool => l.getD C.output false)
            (exec_bit C.gates roots hlt hfan)
          rw [getD_map_bit, roots_bits ⟨r, hlt⟩] at hh
          exact hh.trans (he ⟨r, hlt⟩)
        · simp [hlt]
  exact ⟨q, bank, by simpa only [Nat.zero_add] using hq, hr, hout ▸ ha⟩

theorem reaches_fn4_of_circuit {C : Circuit} (hfan : FanInTwo C)
    (he : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = fn4 x) :
    Reaches (binaryCount C.gates) target := by
  have hm : target &&& full = target := by decide
  rw [← hm]
  apply reaches_table_of_circuit hfan
  intro r
  simpa only [fn4, tableIndex_row] using he (row r)

theorem reaches_of_hasCircuitSize {t : Nat} (h : HasCircuitSize 4 fn4 t) :
    Reaches t target := by
  obtain ⟨C, hfan, hs, he⟩ := h
  have hc := binaryCount_add_notCount C hfan
  exact (reaches_fn4_of_circuit hfan he).mono (by omega)

theorem reaches_four_of_twoNot {C : Circuit} (hfan : FanInTwo C)
    (hs : C.size ≤ 6) (hn : 2 ≤ PEqualNP.NotBracket.notCount C)
    (he : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = fn4 x) :
    Reaches 4 target :=
  (reaches_fn4_of_circuit hfan he).mono (binaryCount_le_four_of_twoNot C hfan hs hn)

end PEqualNP.Outside.V_meta_71225__k9_aux.Signed
namespace PEqualNP.Outside.V_meta_71225__k9_aux.Relabel
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.V_meta_71225__k9_aux.Relabel

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Composition

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Library.LRAT.LinkN

abbrev target5 (x : Fin 5 → Bool) : Bool := EndpointCut.table (tableIndex x)

def rotate : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def swapped (x : Fin 5 → Bool) : Bool := target5 (x ∘ rotate)

theorem swappedLastMatters : ∃ x : Fin 5 → Bool,
    swapped (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ swapped x := by
  exact ⟨fun i => (4 : Nat).testBit i.val, by decide +kernel⟩

theorem swappedNonconstant : ∃ y z : Fin 4 → Bool,
    swapped (Fin.snoc y false) ≠ swapped (Fin.snoc z false) := by
  exact ⟨fun _ => false, fun i => (7 : Nat).testBit i.val, by decide +kernel⟩

theorem swappedExact : ∀ y : Fin 4 → Bool, swapped (Fin.snoc y false) = Signed.fn4 y := by
  decide +kernel

private theorem relabelFan {C : Circuit} (h : FanInTwo C) (π : Fin n → Fin m) :
    FanInTwo (Relabel.relabel n m π C) := by
  intro g hg
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hg
  exact ⟨(h old hold).1, by simpa [Relabel.relGate] using (h old hold).2⟩

private theorem relabelEval (C : Circuit) (π : Fin n → Fin m) (x : Fin m → Bool) :
    (Relabel.relabel n m π C).eval (List.ofFn x) = C.eval (List.ofFn (x ∘ π)) := by
  have h := (Relabel.rel_fold n m π C.gates _ _ (Relabel.rel_init n m π x)).2.2 C.output
  exact h

private theorem relabelNotCount (C : Circuit) (π : Fin n → Fin m) :
    ChargedRestriction.notCount (Relabel.relabel n m π C).gates =
      PEqualNP.NotBracket.notCount C := by
  unfold ChargedRestriction.notCount PEqualNP.NotBracket.notCount Relabel.relabel
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro g _
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp [Relabel.relGate, Function.comp_def]

private theorem chargedCount_eq (gates : List Gate) :
    ChargedRestriction.chargedCount gates = Signed.binaryCount gates := by
  induction gates with
  | nil => rfl
  | cons gate gates ih =>
    obtain ⟨op, inputs⟩ := gate
    cases op <;> simp_all [ChargedRestriction.chargedCount, ChargedRestriction.isCharged,
      Signed.binaryCount, Signed.gateCharge, Nat.add_comm]

def MonotoneImpossible : Prop := ∀ C : Circuit,
    C.size ≤ 7 →
    (∀ gate ∈ C.gates, (gate.op = GateOp.and ∨ gate.op = GateOp.or) ∧ gate.inputs.length ≤ 2) →
    (∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = !(target5 x)) → False

private theorem row_index (r : Fin 32) :
    tableIndex (fun i : Fin 5 => r.val.testBit i.val) = r.val := by
  have h : ∀ s : Fin 32, tableIndex (fun i : Fin 5 => s.val.testBit i.val) = s.val := by
    decide +kernel
  exact h r

theorem noEight (monotone : MonotoneImpossible) (signed : ¬ Signed.Reaches 5 Signed.target) :
    ¬ HasCircuitSize 5 target5 8 := by
  classical
  rintro ⟨C, hfan, hsize, heval⟩
  have hv := valid_ofCirc 5 8 EndpointCut.table (· < 32) C hfan hsize (fun r hr => by
    change C.eval (List.ofFn fun i : Fin 5 => r.testBit i.val) = EndpointCut.table r
    rw [heval, target5, row_index ⟨r, hr⟩])
  let M := ofCirc 5 8 C
  obtain ⟨j, hj, hnot⟩ := EndpointCut.modelNeedsNot (M := M) hv
  by_cases hone : ∀ i < 8, M.op i = 3 → i = j
  · obtain ⟨D, hdsize, hdfan, hdval⟩ := EndpointCut.beforeUniqueNot hv hj hnot hone
    exact monotone D hdsize hdfan hdval
  · push Not at hone
    obtain ⟨i, hi, hop, hne⟩ := hone
    let Cm := EndpointCut.modelCircuit M
    let Cr := Relabel.relabel 5 5 rotate Cm
    have hrfan := relabelFan (EndpointCut.modelCircuit_fanInTwo M) rotate
    have hrsize : Cr.gates.length ≤ 8 := by
      change (Cm.gates.map (Relabel.relGate 5 5 rotate)).length ≤ 8
      rw [List.length_map]
      exact (EndpointCut.modelCircuit_size M).le
    have hrnot : 2 ≤ ChargedRestriction.notCount Cr.gates := by
      rw [relabelNotCount]
      exact EndpointCut.modelCircuit_two_le_notCount M hi hj hne hop hnot
    have hrval : ∀ x : Fin 5 → Bool, Cr.eval (List.ofFn x) = swapped x := by
      intro x
      rw [relabelEval]
      exact EndpointCut.modelCircuit_eval hv (x ∘ rotate)
    obtain ⟨D, hdfan, hds, hdeval⟩ := ChargedRestriction.gate_elim_charged_le_five 4 Cr false
      hrfan hrsize hrnot (by simpa only [hrval] using swappedLastMatters)
      (by simpa only [hrval] using swappedNonconstant)
    have htarget : ∀ y : Fin 4 → Bool, D.eval (List.ofFn y) = Signed.fn4 y := by
      intro y
      rw [hdeval, hrval, swappedExact]
    apply signed
    apply (Signed.reaches_fn4_of_circuit hdfan htarget).mono
    rwa [← chargedCount_eq]

end PEqualNP.Outside.V_meta_71225__k9_aux.Composition

namespace PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck

def lowRows : List Nat := [7, 9, 10, 12, 3, 5, 6, 8]
def highRows : List Nat := [3, 4, 8]

def inputMasks (rows : List Nat) : List Nat :=
  (List.range 4).map fun i =>
    (List.range rows.length).foldl (fun mask j =>
      if (rows.getD j 0).testBit i then mask + 2 ^ j else mask) 0

def lowInputs : List Nat := inputMasks lowRows
def highInputs : List Nat := inputMasks highRows
def lowTarget : Nat := 15
def highTarget : Nat := 6

def eligibleMark (mask : Nat) : Bool := (mask &&& 224) == 0

inductive Op where
  | conj | disj

def Op.run : Op → Nat → Nat → Nat
  | .conj, x, y => x &&& y
  | .disj, x, y => x ||| y

structure Gate where
  op : Op
  lhs : Nat
  rhs : Nat

def Gate.run (gate : Gate) (bank : List Nat) : Nat :=
  gate.op.run (bank.getD gate.lhs 0) (bank.getD gate.rhs 0)

def choices (size : Nat) : List Gate :=
  (List.range size).flatMap fun rhs =>
    (List.range rhs).flatMap fun lhs => [⟨.conj, lhs, rhs⟩, ⟨.disj, lhs, rhs⟩]

def rawWords : List Nat → List Nat
  | [] => []
  | a :: rest => rest.flatMap (fun b => [a &&& b, a ||| b]) ++ rawWords rest

def fresh (bank : List Nat) : List Nat :=
  (rawWords bank).eraseDups.filter fun word => !(bank.contains word)

def insertMask (mask : Nat) : List Nat → List Nat
  | [] => [mask]
  | x :: xs => if mask ≤ x then mask :: x :: xs else x :: insertMask mask xs

def armLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then armLE xs ys else decide (x ≤ y)

def kernelMerge (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, left, right => left ++ right
  | _+1, [], right => right
  | _+1, left, [] => left
  | fuel+1, x :: xs, y :: ys =>
    if le x y then x :: kernelMerge le fuel xs (y :: ys)
    else y :: kernelMerge le fuel (x :: xs) ys

def kernelSort (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | fuel+1, x :: y :: rest =>
    let input := x :: y :: rest
    let middle := input.length / 2
    kernelMerge le input.length (kernelSort le fuel (input.take middle))
      (kernelSort le fuel (input.drop middle))

theorem mem_kernelMerge (le : α → α → Bool) (fuel : Nat) (left right : List α) (word : α) :
    word ∈ kernelMerge le fuel left right ↔ word ∈ left ++ right := by
  induction fuel generalizing left right with
  | zero => rfl
  | succ fuel ih =>
    cases left with
    | nil => simp [kernelMerge]
    | cons x xs =>
      cases right with
      | nil => simp [kernelMerge]
      | cons y ys =>
        simp only [kernelMerge]
        split <;> simp only [List.mem_cons, ih, List.mem_append] <;> tauto

theorem mem_kernelSort (le : α → α → Bool) (fuel : Nat) (xs : List α) (word : α) :
    word ∈ kernelSort le fuel xs ↔ word ∈ xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · rfl
    · rfl
    · simp only [kernelSort, mem_kernelMerge, List.mem_append, ih]
      rw [← List.mem_append, List.take_append_drop]

def uniqueArms (arms : List (List Nat)) : List (List Nat) :=
  (kernelSort armLE 16 arms).foldr (fun arm acc =>
    match acc with
    | [] => [arm]
    | first :: _ => if arm == first then acc else arm :: acc) []

def grow (arms : List (List Nat)) : List (List Nat) :=
  uniqueArms (arms.flatMap fun arm =>
    (fresh (lowInputs ++ arm)).map fun word => insertMask word arm)

def closes (bank : List Nat) (word : Nat) : Bool :=
  bank.any fun old => ((old &&& word) == lowTarget) || ((old ||| word) == lowTarget)

def shardArms (first second : Nat) : List (List Nat) :=
  let prefixes := grow (grow [insertMask second [first]])
  uniqueArms (prefixes.flatMap fun arm =>
    let bank := lowInputs ++ arm
    ((fresh bank).filter (closes bank)).map fun word => insertMask word arm)

def branchArms (first : Nat) : List (List Nat) :=
  (fresh (lowInputs ++ [first])).flatMap (shardArms first)

def firstCases : List Nat := kernelSort (fun a b => decide (a ≤ b)) 16 (fresh lowInputs)

def allArms : List (List Nat) := uniqueArms (firstCases.flatMap branchArms)

def realizations : Nat → List Nat → List Nat → List (List Gate)
  | 0, bank, remaining =>
    if remaining.isEmpty then
      ((choices bank.length).filter fun gate => gate.run bank == lowTarget).map
        fun gate => [gate]
    else []
  | fuel + 1, bank, remaining =>
    (choices bank.length).flatMap fun gate =>
      let word := gate.run bank
      if remaining.contains word then
        (realizations fuel (bank ++ [word]) (remaining.filter fun x => x != word)).map
          fun tail => gate :: tail
      else []

def operandValues (mark : Nat) (bank : List Nat) (wire : Nat) : List Nat :=
  let direct := bank.getD wire 0
  if wire == mark then [direct, 7] else [direct]

def highHit (mark : Nat) : List Gate → List Nat → Bool
  | [], bank => bank.getLast? == some highTarget
  | gate :: rest, bank =>
    (operandValues mark bank gate.lhs).any fun x =>
      (operandValues mark bank gate.rhs).any fun y =>
        highHit mark rest (bank ++ [gate.op.run x y])

def lowTrace (gates : List Gate) : List Nat :=
  gates.foldl (fun bank gate => bank ++ [gate.run bank]) lowInputs

def freshTrace : List Gate → List Nat → Prop
  | [], _ => True
  | gate :: rest, bank =>
    gate.lhs < gate.rhs ∧ gate.rhs < bank.length ∧ gate.run bank ∉ bank ∧
      freshTrace rest (bank ++ [gate.run bank])

def PackedCounterexample (gates : List Gate) (mark : Nat) : Prop :=
  gates.length = 6 ∧ freshTrace gates lowInputs ∧
    (∃ last, gates.getLast? = some last ∧ last.rhs = 8) ∧
    (lowTrace gates).getLast? = some lowTarget ∧
    4 ≤ mark ∧ mark < 9 ∧ eligibleMark ((lowTrace gates).getD mark 0) = true ∧
    highHit mark gates highInputs = true

def realizationHits (gates : List Gate) : Bool :=
  let trace := lowTrace gates
  (List.range 5).any fun i =>
    let mark := 4 + i
    eligibleMark (trace.getD mark 0) && highHit mark gates highInputs

def armHits (arm : List Nat) : Bool :=
  (realizations 5 lowInputs arm).any realizationHits

def branchReport (first : Nat) : Nat × Bool :=
  let arms := branchArms first
  (arms.length, arms.any armHits)

def check : Bool := firstCases.any fun first => (branchArms first).any armHits

private theorem mem_choices {size : Nat} {gate : Gate}
    (hlt : gate.lhs < gate.rhs) (hbound : gate.rhs < size) :
    gate ∈ choices size := by
  unfold choices
  apply List.mem_flatMap.2
  refine ⟨gate.rhs, List.mem_range.2 hbound, ?_⟩
  apply List.mem_flatMap.2
  refine ⟨gate.lhs, List.mem_range.2 hlt, ?_⟩
  rcases gate with ⟨op, lhs, rhs⟩
  cases op <;> simp

private def keepArm (arm : List Nat) (acc : List (List Nat)) : List (List Nat) :=
  match acc with
  | [] => [arm]
  | first :: _ => if arm == first then acc else arm :: acc

private theorem mem_keepArm {query arm : List Nat} {acc : List (List Nat)} :
    query ∈ keepArm arm acc ↔ query = arm ∨ query ∈ acc := by
  cases acc with
  | nil => simp [keepArm]
  | cons first rest =>
    by_cases h : arm = first
    · subst arm
      simp [keepArm] <;> tauto
    · simp [keepArm, h]

private theorem mem_foldKeep {query : List Nat} {arms : List (List Nat)} :
    query ∈ arms.foldr keepArm [] ↔ query ∈ arms := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    simp only [List.foldr_cons, mem_keepArm, ih, List.mem_cons]

theorem mem_uniqueArms {arm : List Nat} {arms : List (List Nat)} :
    arm ∈ uniqueArms arms ↔ arm ∈ arms := by
  change arm ∈ (kernelSort armLE 16 arms).foldr keepArm [] ↔ arm ∈ arms
  rw [mem_foldKeep]
  exact mem_kernelSort armLE 16 arms arm

theorem mem_insertMask {query word : Nat} {arm : List Nat} :
    query ∈ insertMask word arm ↔ query = word ∨ query ∈ arm := by
  induction arm with
  | nil => simp [insertMask]
  | cons x rest ih =>
    by_cases h : word ≤ x
    · simp [insertMask, h]
    · simp [insertMask, h, ih] <;> tauto

private theorem getD_mem {bank : List Nat} {i : Nat} (hi : i < bank.length) :
    bank.getD i 0 ∈ bank := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem raw_of_values {bank : List Nat} {op : Op} {x y : Nat}
    (hx : x ∈ bank) (hy : y ∈ bank) (hne : x ≠ y) : op.run x y ∈ rawWords bank := by
  induction bank with
  | nil => simp at hx
  | cons head rest ih =>
    simp only [List.mem_cons] at hx hy
    simp only [rawWords, List.mem_append, List.mem_flatMap]
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact False.elim (hne rfl)
      · exact Or.inl ⟨y, hy, by cases op <;> simp [Op.run]⟩
    · rcases hy with rfl | hy
      · exact Or.inl ⟨x, hx, by cases op <;> simp [Op.run, Nat.and_comm, Nat.or_comm]⟩
      · exact Or.inr (ih hx hy)

private theorem fresh_of_values {bank : List Nat} {op : Op} {x y : Nat}
    (hx : x ∈ bank) (hy : y ∈ bank) (hf : op.run x y ∉ bank) :
    op.run x y ∈ fresh bank := by
  have hne : x ≠ y := by
    intro same
    apply hf
    rw [← same]
    cases op <;> simpa [Op.run] using hx
  exact List.mem_filter.2 ⟨List.mem_eraseDups.2 (raw_of_values hx hy hne), by
    simp [List.contains_eq_mem, hf]⟩

private def SameWires (left right : List Nat) : Prop :=
  ∀ x, x ∈ left ↔ x ∈ right

private theorem sameWires_insert {bank arm : List Nat} (word : Nat)
    (h : SameWires bank (lowInputs ++ arm)) :
    SameWires (bank ++ [word]) (lowInputs ++ insertMask word arm) := by
  intro x
  have hx := h x
  simp only [List.mem_append, List.mem_singleton, mem_insertMask] at hx ⊢ <;> tauto

private theorem fresh_of_sameWires {bank bank' : List Nat} {gate : Gate}
    (hs : SameWires bank bank')
    (hlt : gate.lhs < gate.rhs) (hbound : gate.rhs < bank.length)
    (hf : gate.run bank ∉ bank) : gate.run bank ∈ fresh bank' := by
  change gate.op.run (bank.getD gate.lhs 0) (bank.getD gate.rhs 0) ∈ fresh bank'
  apply fresh_of_values
  · exact (hs _).1 (getD_mem (lt_trans hlt hbound))
  · exact (hs _).1 (getD_mem hbound)
  · exact fun h => hf ((hs _).2 h)

private theorem insert_mem_grow {arms : List (List Nat)} {arm : List Nat} {word : Nat}
    (ha : arm ∈ arms) (hw : word ∈ fresh (lowInputs ++ arm)) :
    insertMask word arm ∈ grow arms := by
  unfold grow
  apply mem_uniqueArms.2
  exact List.mem_flatMap.2 ⟨arm, ha, List.mem_map.2 ⟨word, hw, rfl⟩⟩

private theorem insert_mem_branchArms {first second word : Nat} {arm : List Nat}
    (hs : second ∈ fresh (lowInputs ++ [first]))
    (ha : arm ∈ grow (grow [insertMask second [first]]))
    (hw : word ∈ fresh (lowInputs ++ arm))
    (hc : closes (lowInputs ++ arm) word = true) :
    insertMask word arm ∈ branchArms first := by
  apply List.mem_flatMap.2
  refine ⟨second, hs, ?_⟩
  unfold shardArms
  apply mem_uniqueArms.2
  exact List.mem_flatMap.2
    ⟨arm, ha, List.mem_map.2 ⟨word, List.mem_filter.2 ⟨hw, hc⟩, rfl⟩⟩

theorem getD_snoc (bank : List Nat) (word : Nat) :
    (bank ++ [word]).getD bank.length 0 = word := by
  induction bank with
  | nil => rfl
  | cons x rest ih =>
    simpa only [List.cons_append, List.length_cons, List.getD_cons_succ] using ih

private theorem closes_of_last {bank arm : List Nat} {word : Nat} {gate : Gate}
    (hs : SameWires bank (lowInputs ++ arm))
    (hrhs : gate.rhs = bank.length) (hlt : gate.lhs < gate.rhs)
    (hout : gate.run (bank ++ [word]) = lowTarget) :
    closes (lowInputs ++ arm) word = true := by
  have hi : gate.lhs < bank.length := hrhs ▸ hlt
  have hl : (bank ++ [word]).getD gate.lhs 0 = bank.getD gate.lhs 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hr : (bank ++ [word]).getD gate.rhs 0 = word := by
    simpa only [hrhs] using getD_snoc bank word
  have hv : gate.op.run (bank.getD gate.lhs 0) word = lowTarget := by
    simpa only [Gate.run, hl, hr] using hout
  unfold closes
  apply List.any_eq_true.2
  refine ⟨bank.getD gate.lhs 0, (hs _).1 (getD_mem hi), ?_⟩
  rw [Bool.or_eq_true]
  cases hop : gate.op with
  | conj => left; simpa [hop, Op.run] using hv
  | disj => right; simpa [hop, Op.run] using hv

private def masksFrom (bank : List Nat) : List Gate → List Nat
  | [] => []
  | gate :: rest =>
    let word := gate.run bank
    word :: masksFrom (bank ++ [word]) rest

private theorem not_mem_masksFrom {gates : List Gate} {bank : List Nat} {word : Nat}
    (ht : freshTrace gates bank) (hw : word ∈ bank) :
    word ∉ masksFrom bank gates := by
  induction gates generalizing bank with
  | nil => simp [masksFrom]
  | cons gate rest ih =>
    rcases ht with ⟨_, _, hf, ht⟩
    change word ∉ gate.run bank :: masksFrom (bank ++ [gate.run bank]) rest
    intro hm
    rcases List.mem_cons.1 hm with he | hm
    · exact hf (he ▸ hw)
    · exact (ih ht (List.mem_append.2 (Or.inl hw))) hm

private theorem freshTrace_prefix {earlier suffix : List Gate} {bank : List Nat}
    (ht : freshTrace (earlier ++ suffix) bank) : freshTrace earlier bank := by
  induction earlier generalizing bank with
  | nil => trivial
  | cons gate rest ih =>
    rcases ht with ⟨hlt, hbound, hf, ht⟩
    exact ⟨hlt, hbound, hf, ih ht⟩

private theorem realizations_complete {earlier : List Gate} {bank remaining : List Nat}
    {last : Gate} (ht : freshTrace (earlier ++ [last]) bank)
    (hm : SameWires remaining (masksFrom bank earlier))
    (hout : last.run (bank ++ masksFrom bank earlier) = lowTarget) :
    earlier ++ [last] ∈ realizations earlier.length bank remaining := by
  induction earlier generalizing bank remaining with
  | nil =>
    have he : remaining = [] := by
      cases remaining with
      | nil => rfl
      | cons word rest =>
        have bad := (hm word).1 (by simp)
        simp [masksFrom] at bad
    subst remaining
    rcases ht with ⟨hlt, hbound, _, _⟩
    have hv : last.run bank = lowTarget := by simpa [masksFrom] using hout
    change [last] ∈
      ((choices bank.length).filter fun gate => gate.run bank == lowTarget).map
        (fun gate => [gate])
    refine List.mem_map.2 ⟨last, List.mem_filter.2 ⟨mem_choices hlt hbound, ?_⟩, rfl⟩
    simp [hv]
  | cons gate rest ih =>
    rcases ht with ⟨hlt, hbound, _, ht⟩
    let word := gate.run bank
    let next := bank ++ [word]
    have hw : word ∈ remaining := (hm word).2 (by simp [masksFrom, word])
    have htest : remaining.contains word = true := List.contains_iff.2 hw
    have htail : freshTrace rest next := freshTrace_prefix ht
    have habsent : word ∉ masksFrom next rest :=
      not_mem_masksFrom htail (by simp [next])
    have hm' : SameWires (remaining.filter fun x => x != word) (masksFrom next rest) := by
      intro x
      constructor
      · intro hx
        have hx' := List.mem_filter.1 hx
        have hne : x ≠ word := by simpa using hx'.2
        have hmem := (hm x).1 hx'.1
        exact ((List.mem_cons.1 hmem).resolve_left hne)
      · intro hx
        have hne : x ≠ word := fun he => habsent (he ▸ hx)
        have hmem : x ∈ masksFrom bank (gate :: rest) :=
          List.mem_cons_of_mem word hx
        exact List.mem_filter.2 ⟨(hm x).2 hmem, by simpa using hne⟩
    have hout' : last.run (next ++ masksFrom next rest) = lowTarget := by
      simpa only [next, word, masksFrom, List.append_assoc, List.cons_append, List.nil_append]
        using hout
    have hnext := ih ht hm' hout'
    simp only [List.cons_append, List.length_cons, realizations]
    apply List.mem_flatMap.2
    refine ⟨gate, mem_choices hlt hbound, ?_⟩
    change gate :: (rest ++ [last]) ∈
      (if remaining.contains word then
        (realizations rest.length next (remaining.filter fun x => x != word)).map
          (fun tail => gate :: tail)
      else [])
    rw [if_pos htest]
    exact List.mem_map.2 ⟨rest ++ [last], hnext, rfl⟩

theorem six_gates {gates : List Gate} (h : gates.length = 6) :
    ∃ g1 g2 g3 g4 g5 g6 : Gate, gates = [g1, g2, g3, g4, g5, g6] := by
  rcases gates with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, rest⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at h
  all_goals try omega
  have he : rest.length = 0 := by omega
  have hr : rest = [] := List.length_eq_zero_iff.1 he
  subst rest
  exact ⟨g1, g2, g3, g4, g5, g6, rfl⟩

private theorem realizationHits_of_mark {gates : List Gate} {mark : Nat}
    (hlo : 4 ≤ mark) (hhi : mark < 9)
    (hp : eligibleMark ((lowTrace gates).getD mark 0) = true)
    (hh : highHit mark gates highInputs = true) : realizationHits gates = true := by
  unfold realizationHits
  apply List.any_eq_true.2
  refine ⟨mark - 4, List.mem_range.2 (by omega), ?_⟩
  have he : 4 + (mark - 4) = mark := by omega
  rw [List.getD_eq_getElem?_getD] at hp
  simp [he, hp, hh]

private theorem check_of_arm {first : Nat} {arm : List Nat} {gates : List Gate}
    (hfirst : first ∈ firstCases) (harm : arm ∈ branchArms first)
    (hg : gates ∈ realizations 5 lowInputs arm) (hh : realizationHits gates = true) :
    check = true := by
  have hgate : armHits arm = true :=
    (List.any_eq_true (l := realizations 5 lowInputs arm) (p := realizationHits)).2
      ⟨gates, hg, hh⟩
  have hbranch : (branchArms first).any armHits = true :=
    (List.any_eq_true (l := branchArms first) (p := armHits)).2 ⟨arm, harm, hgate⟩
  exact (List.any_eq_true (l := firstCases) (p := fun f => (branchArms f).any armHits)).2
    ⟨first, hfirst, hbranch⟩

set_option maxHeartbeats 2000000 in

theorem packedCounterexample_implies_check {gates : List Gate} {mark : Nat}
    (h : PackedCounterexample gates mark) : check = true := by
  rcases h with ⟨hlen, ht, hlast, hlow, hlo, hhi, hp, hh⟩
  have hhit := realizationHits_of_mark hlo hhi hp hh
  obtain ⟨g1, g2, g3, g4, g5, g6, rfl⟩ := six_gates hlen
  have htrace := ht
  rcases ht with ⟨hl1, hb1, hf1, hl2, hb2, hf2, hl3, hb3, hf3,
    hl4, hb4, hf4, hl5, hb5, hf5, hl6, _, _, _⟩
  obtain ⟨last, he, hrhs⟩ := hlast
  have he' : g6 = last := Option.some.inj he
  subst last
  let w1 := g1.run lowInputs
  let b1 := lowInputs ++ [w1]
  let w2 := g2.run b1
  let b2 := b1 ++ [w2]
  let w3 := g3.run b2
  let b3 := b2 ++ [w3]
  let w4 := g4.run b3
  let b4 := b3 ++ [w4]
  let w5 := g5.run b4
  let b5 := b4 ++ [w5]
  let a2 := insertMask w2 [w1]
  let a3 := insertMask w3 a2
  let a4 := insertMask w4 a3
  let a5 := insertMask w5 a4
  have s1 : SameWires b1 (lowInputs ++ [w1]) := fun _ => Iff.rfl
  have s2 : SameWires b2 (lowInputs ++ a2) := sameWires_insert w2 s1
  have s3 : SameWires b3 (lowInputs ++ a3) := sameWires_insert w3 s2
  have s4 : SameWires b4 (lowInputs ++ a4) := sameWires_insert w4 s3
  have hfirst : w1 ∈ firstCases := by
    unfold firstCases
    exact (mem_kernelSort _ _ _ _).2
      (fresh_of_sameWires (fun _ => Iff.rfl) hl1 hb1 hf1)
  have firstTwo := fresh_of_sameWires s1 hl2 hb2 hf2
  have m3 : a3 ∈ grow [a2] :=
    insert_mem_grow (by simp) (fresh_of_sameWires s2 hl3 hb3 hf3)
  have m4 : a4 ∈ grow (grow [a2]) :=
    insert_mem_grow m3 (fresh_of_sameWires s3 hl4 hb4 hf4)
  have hfinal : g6.run b5 = lowTarget := by
    change (b5 ++ [g6.run b5]).getLast? = some lowTarget at hlow
    rw [List.getLast?_append_cons] at hlow
    exact Option.some.inj hlow
  have hindex : g6.rhs = b4.length := hrhs
  have m5 : a5 ∈ branchArms w1 :=
    insert_mem_branchArms firstTwo m4 (fresh_of_sameWires s4 hl5 hb5 hf5)
      (closes_of_last s4 hindex hl6 hfinal)
  let earlier := [g1, g2, g3, g4, g5]
  have hm : SameWires a5 (masksFrom lowInputs earlier) := by
    intro x
    change x ∈ a5 ↔ x ∈ [w1, w2, w3, w4, w5]
    simp only [a5, a4, a3, a2, mem_insertMask, List.mem_cons, List.not_mem_nil,
      or_assoc, or_comm, or_left_comm]
  have hb5' : lowInputs ++ masksFrom lowInputs earlier = b5 := by
    change lowInputs ++ [w1, w2, w3, w4, w5] = b5
    simp only [b5, b4, b3, b2, b1, List.append_assoc, List.cons_append, List.nil_append]
  have houtput : g6.run (lowInputs ++ masksFrom lowInputs earlier) = lowTarget := by
    rw [hb5', hfinal]
  have hreal : [g1, g2, g3, g4, g5, g6] ∈ realizations 5 lowInputs a5 :=
    realizations_complete (earlier := earlier) (last := g6) htrace hm houtput
  exact check_of_arm hfirst m5 hreal hhit

end PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck

namespace PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck

structure MarkedGate where
  toGate : Gate
  lhsMarked : Bool
  rhsMarked : Bool

def MarkedGate.Valid (gate : MarkedGate) (mark : Nat) : Prop :=
  (gate.lhsMarked = true → gate.toGate.lhs = mark) ∧
  (gate.rhsMarked = true → gate.toGate.rhs = mark)

def markedOperand (bank : List Nat) (wire : Nat) (marked : Bool) : Nat :=
  if marked then 7 else bank.getD wire 0

def MarkedGate.runHigh (gate : MarkedGate) (bank : List Nat) : Nat :=
  gate.toGate.op.run (markedOperand bank gate.toGate.lhs gate.lhsMarked)
    (markedOperand bank gate.toGate.rhs gate.rhsMarked)

def markedHighRun : List MarkedGate → List Nat → List Nat
  | [], bank => bank
  | gate :: rest, bank => markedHighRun rest (bank ++ [gate.runHigh bank])

private theorem markedOperand_mem {mark wire : Nat} {bank : List Nat} {marked : Bool}
    (h : marked = true → wire = mark) :
    markedOperand bank wire marked ∈ operandValues mark bank wire := by
  cases marked with
  | false =>
    by_cases he : wire = mark <;> simp [markedOperand, operandValues, he]
  | true =>
    have he : wire = mark := h rfl
    simp [markedOperand, operandValues, he]

theorem highHit_of_markedHighRun {mark : Nat} {gates : List MarkedGate} {bank : List Nat}
    (hvalid : ∀ gate ∈ gates, gate.Valid mark)
    (hout : (markedHighRun gates bank).getLast? = some highTarget) :
    highHit mark (gates.map MarkedGate.toGate) bank = true := by
  induction gates generalizing bank with
  | nil =>
    change bank.getLast? = some highTarget at hout
    change (bank.getLast? == some highTarget) = true
    simp [hout]
  | cons gate rest ih =>
    have hg := hvalid gate (by simp)
    let x := markedOperand bank gate.toGate.lhs gate.lhsMarked
    let y := markedOperand bank gate.toGate.rhs gate.rhsMarked
    change (operandValues mark bank gate.toGate.lhs).any (fun lhs =>
      (operandValues mark bank gate.toGate.rhs).any (fun rhs =>
        highHit mark (rest.map MarkedGate.toGate)
          (bank ++ [gate.toGate.op.run lhs rhs]))) = true
    apply List.any_eq_true.2
    refine ⟨x, markedOperand_mem hg.1, ?_⟩
    apply List.any_eq_true.2
    refine ⟨y, markedOperand_mem hg.2, ?_⟩
    apply ih
    · intro next hnext
      exact hvalid next (List.mem_cons_of_mem gate hnext)
    · exact hout

theorem highHit_of_markedHighInputs {mark : Nat} {gates : List MarkedGate}
    (hvalid : ∀ gate ∈ gates, gate.Valid mark)
    (hout : (markedHighRun gates highInputs).getLast? = some highTarget) :
    highHit mark (gates.map MarkedGate.toGate) highInputs = true :=
  highHit_of_markedHighRun hvalid hout

def Op.runScalar : Op → Bool → Bool → Bool
  | .conj, x, y => x && y
  | .disj, x, y => x || y

theorem Op.run_testBit (op : Op) (x y row : Nat) :
    (op.run x y).testBit row = op.runScalar (x.testBit row) (y.testBit row) := by
  cases op <;> simp [Op.run, Op.runScalar, Nat.testBit_and, Nat.testBit_or]

end PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Reflect

def neg (all x : Nat) : Nat := all ^^^ x

def unsignedInputs (all : Nat) (bank : List Nat) : List Nat := 0 :: all :: bank

def signedInputs (all : Nat) (bank : List Nat) : List Nat :=
  (unsignedInputs all bank ++ bank.map (neg all)).eraseDups

def moves (all : Nat) (signed : Bool) (bank : List Nat) : List Nat :=
  let choices := if signed then signedInputs all bank else unsignedInputs all bank
  let generated := choices.flatMap fun a => choices.flatMap fun b =>
    if signed then [min (a &&& b) (neg all (a &&& b))] else [a &&& b, a ||| b]
  (generated.eraseDups).filter fun x => !(choices.contains x)

def hit (all : Nat) (signed : Bool) (bank : List Nat) (target : Nat) : Bool :=
  (if signed then signedInputs all bank else unsignedInputs all bank).contains target

def finish (all : Nat) (signed : Bool) (bank : List Nat) (target : Nat) : Bool :=
  let choices := if signed then signedInputs all bank else unsignedInputs all bank
  choices.contains target || choices.any (fun a => choices.any fun b =>
    ((a &&& b) == target) || (if signed then neg all (a &&& b) == target else (a ||| b) == target))

def finishTwo (all : Nat) (signed : Bool) (bank : List Nat) (target : Nat) : Bool :=
  let choices := if signed then signedInputs all bank else unsignedInputs all bank
  let new := moves all signed bank
  let allChoices := if signed then choices ++ new ++ new.map (neg all) else choices ++ new
  allChoices.contains target ||
    if signed then
      choices.any fun a =>
        (((a &&& target) == target) && allChoices.any (fun b => (a &&& b) == target)) ||
        (((a &&& neg all target) == neg all target) &&
          allChoices.any (fun b => (a &&& b) == neg all target))
    else
      choices.any fun a => allChoices.any fun b => (a &&& b == target) || (a ||| b == target)

def search (all : Nat) (signed : Bool) (target : Nat) : Nat → List Nat → Bool
  | 0, bank => hit all signed bank target
  | 1, bank => finish all signed bank target
  | 2, bank => finishTwo all signed bank target
  | n+3, bank => finishTwo all signed bank target ||
      (moves all signed bank).any (fun x => search all signed target (n+2) (x :: bank))

def fullInputs : List Nat := [43690, 52428, 61680, 65280]

def frontierInputs : List Nat := [43, 77, 142, 240]

private theorem neg_neg (all x : Nat) : neg all (neg all x) = x := by
  simp [neg, ← Nat.xor_assoc]

private theorem signed_cons (all x : Nat) (bank : List Nat) (w : Nat) :
    w ∈ signedInputs all (x :: bank) ↔
      w = x ∨ w = neg all x ∨ w ∈ signedInputs all bank := by
  simp only [signedInputs, unsignedInputs, List.mem_eraseDups, List.mem_append,
    List.mem_cons, List.map_cons]
  tauto

private theorem signed_contains_neg {all x : Nat} {bank : List Nat}
    (hx : x ∈ signedInputs all bank) : neg all x ∈ signedInputs all bank := by
  simp only [signedInputs, unsignedInputs, List.mem_eraseDups, List.mem_append,
    List.mem_cons, List.mem_map] at hx ⊢
  rcases hx with ((rfl | rfl | hm) | ⟨a, ha, rfl⟩)
  · exact Or.inl (Or.inr (Or.inl (by simp [neg])))
  · exact Or.inl (Or.inl (by simp [neg]))
  · exact Or.inr ⟨x, hm, rfl⟩
  · rw [neg_neg]; exact Or.inl (Or.inr (Or.inr ha))

private theorem canon_choices (all x : Nat) :
    min x (neg all x) = x ∨ min x (neg all x) = neg all x := by
  by_cases h : x ≤ neg all x
  · exact Or.inl (Nat.min_eq_left h)
  · exact Or.inr (Nat.min_eq_right (by omega))

private theorem canon_split {all x w : Nat} (hw : w = min x (neg all x)) :
    w = x ∧ neg all w = neg all x ∨ w = neg all x ∧ neg all w = x := by
  rcases canon_choices all x with e | e
  · exact Or.inl ⟨hw.trans e, congrArg (neg all) (hw.trans e)⟩
  · exact Or.inr ⟨hw.trans e, (congrArg (neg all) (hw.trans e)).trans (neg_neg all x)⟩

private theorem signed_move {all x : Nat} {bank : List Nat} :
    x ∈ moves all true bank ↔
      (∃ a ∈ signedInputs all bank, ∃ b ∈ signedInputs all bank,
        x = min (a &&& b) (neg all (a &&& b))) ∧ x ∉ signedInputs all bank := by
  simp only [moves, if_true, List.mem_filter, List.mem_eraseDups, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, List.contains_eq_mem, Bool.not_eq_true', decide_eq_true_eq]
  aesop

private theorem norm_available {all x : Nat} {bank : List Nat}
    (hx : min x (neg all x) ∈ signedInputs all bank) : x ∈ signedInputs all bank := by
  rcases canon_choices all x with e | e
  · rwa [e] at hx
  · rw [e] at hx
    simpa only [neg_neg] using signed_contains_neg hx

private theorem either_move {all a b : Nat} {bank : List Nat}
    (ha : a ∈ signedInputs all bank) (hb : b ∈ signedInputs all bank) :
    a &&& b ∈ signedInputs all bank ∨
      ∃ w ∈ moves all true bank, a &&& b ∈ signedInputs all (w :: bank) := by
  set q := min (a &&& b) (neg all (a &&& b))
  by_cases hq : q ∈ signedInputs all bank
  · exact Or.inl (norm_available hq)
  · apply Or.inr
    refine ⟨q, signed_move.mpr ⟨⟨a, ha, b, hb, rfl⟩, hq⟩, ?_⟩
    apply norm_available
    exact (signed_cons _ _ _ _).2 (Or.inl rfl)

private theorem signed_absorb {all x : Nat} (hx : x &&& all = x) :
    x &&& neg all x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun y : Nat => y.testBit i) hx
  rw [Nat.testBit_and] at h
  simp only [neg, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  cases ha : all.testBit i <;> cases hb : x.testBit i <;> simp_all

def Bounded (all : Nat) (bank : List Nat) : Prop :=
  ∀ x ∈ signedInputs all bank, x &&& all = x

private theorem signed_bounded {all x : Nat} (hx : x &&& all = x) :
    neg all x &&& all = neg all x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun y : Nat => y.testBit i) hx
  rw [Nat.testBit_and] at h
  simp only [neg, Nat.testBit_and, Nat.testBit_xor]
  cases ha : all.testBit i <;> cases hb : x.testBit i <;> simp_all

private theorem moves_bounded {all x : Nat} {bank : List Nat}
    (hb : Bounded all bank) (hx : x ∈ moves all true bank) :
    x &&& all = x := by
  obtain ⟨⟨a, ha, b, hbb, e⟩, _⟩ := signed_move.mp hx
  have hm : (a &&& b) &&& all = a &&& b := by rw [Nat.and_assoc, hb b hbb]
  rcases canon_split e with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hm
  · exact signed_bounded hm

private theorem bounded_cons {all x : Nat} {bank : List Nat}
    (hb : Bounded all bank) (hx : x ∈ moves all true bank) : Bounded all (x :: bank) := by
  intro w hw
  rcases (signed_cons _ _ _ _).1 hw with rfl | rfl | hw
  · exact moves_bounded hb hx
  · exact signed_bounded (moves_bounded hb hx)
  · exact hb _ hw

def plusOne (all : Nat) (bank : List Nat) : List Nat :=
  signedInputs all bank ++ moves all true bank ++ (moves all true bank).map (neg all)

private theorem plusOne_of_choice {all a : Nat} {bank : List Nat}
    (ha : a ∈ signedInputs all bank) : a ∈ plusOne all bank := by
  simp [plusOne, ha]

private theorem plusOne_of_move {all x a : Nat} {bank : List Nat}
    (hx : x ∈ moves all true bank) (ha : a ∈ signedInputs all (x :: bank)) :
    a ∈ plusOne all bank := by
  rcases (signed_cons _ _ _ _).1 ha with rfl | rfl | ha
  · simp [plusOne, hx]
  · exact List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  · exact plusOne_of_choice ha

private theorem finish_of_hit {all x : Nat} {bank : List Nat}
    (hx : x ∈ signedInputs all bank) : finish all true bank x = true := by
  simp [finish, hx]

private theorem finishTwo_of_hit {all x : Nat} {bank : List Nat}
    (hx : x ∈ plusOne all bank) : finishTwo all true bank x = true := by
  have h : (plusOne all bank).contains x = true := List.contains_iff.2 hx
  change ((plusOne all bank).contains x || _) = true
  rw [h]; rfl

private theorem finish_of_product {all a b x : Nat} {bank : List Nat}
    (ha : a ∈ signedInputs all bank) (hb : b ∈ signedInputs all bank)
    (e : x = a &&& b ∨ x = neg all (a &&& b)) : finish all true bank x = true := by
  simp only [finish, if_true, Bool.or_eq_true, List.any_eq_true]
  right
  refine ⟨a, ha, b, hb, ?_⟩
  rcases e with rfl | rfl <;> simp

private theorem finishTwo_of_product {all a b x : Nat} {bank : List Nat}
    (ha : a ∈ signedInputs all bank) (hb : b ∈ plusOne all bank)
    (e : x = a &&& b ∨ x = neg all (a &&& b)) : finishTwo all true bank x = true := by
  change ((plusOne all bank).contains x || (signedInputs all bank).any (fun u =>
    (((u &&& x) == x) && (plusOne all bank).any (fun v => (u &&& v) == x)) ||
    (((u &&& neg all x) == neg all x) &&
      (plusOne all bank).any (fun v => (u &&& v) == neg all x)))) = true
  rw [Bool.or_eq_true]
  right
  refine List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]
  rcases e with rfl | rfl
  · left
    rw [Bool.and_eq_true]
    refine ⟨?_, List.any_eq_true.2 ⟨b, hb, by simp⟩⟩
    simp [← Nat.and_assoc]
  · right
    simp only [neg_neg]
    rw [Bool.and_eq_true]
    refine ⟨?_, List.any_eq_true.2 ⟨b, hb, by simp⟩⟩
    simp [← Nat.and_assoc]

private theorem finish_after_move {all x a : Nat} {bank : List Nat}
    (hx : x ∈ moves all true bank) (ha : a ∈ signedInputs all (x :: bank)) :
    finish all true bank a = true := by
  obtain ⟨⟨u, hu, v, hv, e⟩, _⟩ := signed_move.mp hx
  have ec := canon_split e
  rcases (signed_cons _ _ _ _).1 ha with rfl | rfl | h
  · exact finish_of_product hu hv (ec.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  · exact finish_of_product hu hv (ec.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  · exact finish_of_hit h

private theorem finishTwo_after_second {all x y a : Nat} {bank : List Nat}
    (hB : Bounded all bank) (hx : x ∈ moves all true bank)
    (hy : y ∈ moves all true (x :: bank)) (ha : a ∈ signedInputs all (y :: x :: bank)) :
    finishTwo all true bank a = true := by
  by_cases hEarly : a ∈ signedInputs all (x :: bank)
  · exact finishTwo_of_hit (plusOne_of_move hx hEarly)
  obtain ⟨⟨u, hu, v, hv, e⟩, _⟩ := signed_move.mp hy
  have ec := canon_split e
  have ht : a = u &&& v ∨ a = neg all (u &&& v) := by
    rcases (signed_cons _ _ _ _).1 ha with rfl | rfl | h
    · exact ec.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    · exact ec.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    · contradiction
  by_cases huu : u ∈ signedInputs all bank
  · exact finishTwo_of_product huu (plusOne_of_move hx hv) ht
  by_cases hvv : v ∈ signedInputs all bank
  · rw [Nat.and_comm] at ht
    exact finishTwo_of_product hvv (plusOne_of_move hx hu) ht
  have hpair : u &&& v ∈ signedInputs all (x :: bank) := by
    have hzero : 0 ∈ signedInputs all (x :: bank) := by simp [signedInputs, unsignedInputs]
    have ha0 := (signed_cons _ _ _ _).1 hu
    have hb0 := (signed_cons _ _ _ _).1 hv
    rcases ha0 with rfl | rfl | h <;> try contradiction
    all_goals rcases hb0 with rfl | rfl | h <;> try contradiction
    · simpa using hu
    · rwa [signed_absorb (moves_bounded hB hx)]
    · rwa [Nat.and_comm, signed_absorb (moves_bounded hB hx)]
    · simpa using hu
  rcases ht with rfl | rfl
  · exact finishTwo_of_hit (plusOne_of_move hx hpair)
  · exact finishTwo_of_hit (plusOne_of_move hx (signed_contains_neg hpair))

inductive Walk (all : Nat) : List Nat → Nat → List Nat → Prop where
  | done (bank) : Walk all bank 0 bank
  | add {bank last : List Nat} {n x : Nat} :
      x ∈ moves all true bank → Walk all (x :: bank) n last → Walk all bank (n+1) last

theorem Walk.snoc {all n x : Nat} {bank last : List Nat} (h : Walk all bank n last)
    (hx : x ∈ moves all true last) : Walk all bank (n+1) (x :: last) := by
  induction h with
  | done b => exact .add hx (.done _)
  | add hm _ ih => exact .add hm (ih hx)

theorem Walk.checked {all n target : Nat} {bank last : List Nat} (h : Walk all bank n last)
    (hb : Bounded all bank) (hat : target ∈ signedInputs all last) :
    search all true target n bank = true := by
  induction h with
  | done b => simpa [search, hit] using (List.contains_iff.2 hat)
  | @add bank last n x hx hrest ih =>
    cases n with
    | zero =>
      cases hrest
      exact finish_after_move hx hat
    | succ n =>
      cases n with
      | zero =>
        cases hrest with
        | add hy hdone =>
          cases hdone
          exact finishTwo_after_second hb hx hy hat
      | succ n =>
        change (finishTwo all true bank target ||
          (moves all true bank).any (fun y => search all true target (n+2) (y :: bank))) = true
        rw [Bool.or_eq_true]
        exact Or.inr (List.any_eq_true.2 ⟨x, hx, ih (bounded_cons hb hx) hat⟩)

inductive Built (all : Nat) (seed : List Nat) : Nat → List Nat → Prop where
  | start : Built all seed 0 seed
  | add {n a b : Nat} {bank : List Nat} : Built all seed n bank →
      a ∈ signedInputs all bank → b ∈ signedInputs all bank →
      Built all seed (n+1) ((a &&& b) :: bank)

private theorem add_inclusion {all x : Nat} {left right : List Nat}
    (h : ∀ y ∈ signedInputs all left, y ∈ signedInputs all right)
    (hx : x ∈ signedInputs all right) :
    ∀ y ∈ signedInputs all (x :: left), y ∈ signedInputs all right := by
  intro y hy
  rcases (signed_cons _ _ _ _).1 hy with rfl | rfl | hy
  · exact hx
  · exact signed_contains_neg hx
  · exact h y hy

theorem Built.simulated {all n : Nat} {seed bank : List Nat} (h : Built all seed n bank) :
    ∃ k ≤ n, ∃ last, Walk all seed k last ∧
      (∀ v ∈ signedInputs all bank, v ∈ signedInputs all last) := by
  induction h with
  | start => exact ⟨0, le_rfl, seed, .done seed, fun _ h => h⟩
  | add hp ha hb ih =>
    obtain ⟨k, hkn, last, hwalk, hsub⟩ := ih
    rcases either_move (hsub _ ha) (hsub _ hb) with hearly | ⟨x, hx, hxval⟩
    · exact ⟨k, by omega, last, hwalk, add_inclusion hsub hearly⟩
    · refine ⟨k+1, by omega, x :: last, hwalk.snoc hx, add_inclusion ?_ hxval⟩
      intro y hy
      exact (signed_cons _ _ _ _).2 (Or.inr (Or.inr (hsub y hy)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem probe : search 255 true 23 3 (2 :: 4 :: frontierInputs) = false := by
  decide +kernel

def pack (rows : List Nat) (word : Nat) : Nat :=
  match rows with
  | [] => 0
  | row :: rest => Nat.bit (word.testBit row) (pack rest word)

theorem pack_zero (rows : List Nat) : pack rows 0 = 0 := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [pack, ih]

theorem pack_and (rows : List Nat) (left right : Nat) :
    pack rows (left &&& right) = (pack rows left &&& pack rows right) := by
  induction rows with
  | nil => simp [pack]
  | cons row rest ih => simp only [pack, Nat.land_bit, Nat.testBit_and, ih]

theorem pack_xor (rows : List Nat) (left right : Nat) :
    pack rows (left ^^^ right) = (pack rows left ^^^ pack rows right) := by
  induction rows with
  | nil => simp [pack]
  | cons row rest ih => simp only [pack, Nat.xor_bit, Nat.testBit_xor, ih]

private theorem pack_avail {all : Nat} {marks bank : List Nat} {word : Nat}
    (available : word ∈ signedInputs all bank) :
    pack marks word ∈ signedInputs (pack marks all) (bank.map (pack marks)) := by
  simp only [signedInputs, unsignedInputs, List.mem_eraseDups, List.mem_append,
    List.mem_cons, List.mem_map] at available ⊢
  rcases available with ((rfl | rfl | hw) | ⟨v, hv, rfl⟩)
  · exact Or.inl (Or.inl (pack_zero marks))
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inr (Or.inr ⟨word, hw, rfl⟩))
  · refine Or.inr ⟨pack marks v, ⟨v, hv, rfl⟩, ?_⟩
    exact (pack_xor marks all v).symm

theorem Built.pack {all : Nat} {seed bank : List Nat} {n : Nat}
    (built : Built all seed n bank) (marks : List Nat) :
    Built (pack marks all) (seed.map (pack marks)) n (bank.map (pack marks)) := by
  induction built with
  | start => exact .start
  | add prev ha hb ih =>
    simpa only [List.map_cons, pack_and] using
      Built.add ih (pack_avail (marks := marks) ha) (pack_avail (marks := marks) hb)

def signedRows : List Nat := [3, 5, 6, 7, 8, 9, 10, 12]

theorem packedEndpoints :
    pack signedRows 65535 = 255 ∧
      fullInputs.map (pack signedRows) = frontierInputs ∧
      pack signedRows 383 = 23 := by decide +kernel

theorem Built.extend {all k steps : Nat} {base seed bank out : List Nat}
    (first : Built all base k bank) (rest : Built all seed steps out)
    (included : ∀ w ∈ signedInputs all seed, w ∈ signedInputs all bank) :
    ∃ final, Built all base (k + steps) final ∧
      (∀ w ∈ signedInputs all out, w ∈ signedInputs all final) := by
  induction rest with
  | start => exact ⟨bank, by simpa using first, included⟩
  | add prev ha hb ih =>
    obtain ⟨last, built, incl⟩ := ih
    have hnew := Built.add built (incl _ ha) (incl _ hb)
    refine ⟨_, hnew, add_inclusion (fun w hw => ?_) ?_⟩
    · exact (signed_cons _ _ _ _).2 (Or.inr (Or.inr (incl w hw)))
    · exact (signed_cons _ _ _ _).2 (Or.inl rfl)

theorem Walk.asBuilt {all n : Nat} {bank final : List Nat} (walk : Walk all bank n final) :
    ∃ out, Built all bank n out ∧
      (∀ w ∈ signedInputs all final, w ∈ signedInputs all out) := by
  induction walk with
  | done => exact ⟨_, .start, fun _ h => h⟩
  | @add bank final n w step tail ih =>
    obtain ⟨⟨a, ha, b, hb, he⟩, _⟩ := signed_move.mp step
    obtain ⟨out, rest, incl⟩ := ih
    have built := Built.add Built.start ha hb
    have chosen : w ∈ signedInputs all ((a &&& b) :: bank) := by
      rcases canon_split he with ⟨h, _⟩ | ⟨h, _⟩
      · exact (signed_cons _ _ _ _).2 (Or.inl h)
      · exact (signed_cons _ _ _ _).2 (Or.inr (Or.inl h))
    have moveIncl : ∀ w ∈ signedInputs all bank,
        w ∈ signedInputs all ((a &&& b) :: bank) :=
      fun _ h => (signed_cons _ _ _ _).2 (Or.inr (Or.inr h))
    obtain ⟨last, trail, carry⟩ := built.extend rest (add_inclusion moveIncl chosen)
    exact ⟨last, by simpa [Nat.add_comm] using trail, fun w hw => carry w (incl w hw)⟩

def rowSymmetries : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [7, 6, 5, 4, 3, 2, 1, 0],
   [1, 0, 2, 3, 4, 5, 7, 6], [6, 7, 5, 4, 3, 2, 0, 1],
   [0, 2, 1, 3, 4, 6, 5, 7], [7, 5, 6, 4, 3, 1, 2, 0],
   [2, 0, 1, 3, 4, 6, 7, 5], [5, 7, 6, 4, 3, 1, 0, 2],
   [1, 2, 0, 3, 4, 7, 5, 6], [6, 5, 7, 4, 3, 0, 2, 1],
   [2, 1, 0, 3, 4, 7, 6, 5], [5, 6, 7, 4, 3, 0, 1, 2]]

def orbitReps : List Nat := [4, 9, 11, 68]

def orbitWitness (w : Nat) (marks : List Nat) (rep : Nat) : Bool :=
  pack marks 255 == 255 &&
    ((pack marks 23 == 23) || (pack marks 23 == 232)) &&
    ((pack marks w == rep) || (pack marks w == neg 255 rep)) &&
    (frontierInputs.map (pack marks)).all ((signedInputs 255 frontierInputs).contains ·)

theorem everyFirstHasOrbit : (moves 255 true frontierInputs).all (fun w =>
    rowSymmetries.any (fun marks => orbitReps.any (orbitWitness w marks))) = true := by
  decide +kernel

theorem frontierBound : Bounded 255 frontierInputs := by
  have h : (signedInputs 255 frontierInputs).all (fun w => (w &&& 255) == w) = true := by
    decide +kernel
  intro x hx
  exact Nat.beq_eq.mp ((List.all_eq_true.mp h) x hx)

private theorem signed_inclusion {all : Nat} {left right : List Nat}
    (included : ∀ w ∈ left, w ∈ signedInputs all right) :
    ∀ w ∈ signedInputs all left, w ∈ signedInputs all right := by
  intro w hw
  simp only [signedInputs, unsignedInputs, List.mem_eraseDups, List.mem_append,
    List.mem_cons, List.mem_map] at hw
  rcases hw with ((rfl | rfl | hleft) | ⟨v, hv, rfl⟩)
  · simp [signedInputs, unsignedInputs]
  · simp [signedInputs, unsignedInputs]
  · exact included w hleft
  · exact signed_contains_neg (included v hv)

private theorem move_to_rep {w rep n : Nat} {marks out : List Nat}
    (isOrbit : orbitWitness w marks rep = true)
    (tail : Walk 255 (w :: frontierInputs) n out)
    (goalIn : 23 ∈ signedInputs 255 out) :
    ∃ final, Built 255 (rep :: frontierInputs) n final ∧ 23 ∈ signedInputs 255 final := by
  simp only [orbitWitness, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at isOrbit
  obtain ⟨⟨⟨hfull, htarget⟩, hw⟩, hfront⟩ := isOrbit
  obtain ⟨source, trail, carry⟩ := tail.asBuilt
  have packed := trail.pack marks
  simp only [List.map_cons, hfull] at packed
  have hm : pack marks 23 ∈ signedInputs 255 (source.map (pack marks)) := by
    simpa only [hfull] using pack_avail (marks := marks) (carry 23 goalIn)
  have hr : ∀ v ∈ frontierInputs.map (pack marks), v ∈ signedInputs 255 frontierInputs := by
    intro v hv
    exact List.contains_iff_mem.mp ((List.all_eq_true.mp hfront) v hv)
  have hr' : ∀ v ∈ signedInputs 255 (frontierInputs.map (pack marks)),
      v ∈ signedInputs 255 (rep :: frontierInputs) := by
    intro v hv
    exact (signed_cons _ _ _ _).2 (Or.inr (Or.inr (signed_inclusion hr v hv)))
  have hx : pack marks w ∈ signedInputs 255 (rep :: frontierInputs) := by
    rcases hw with e | e
    · exact (signed_cons _ _ _ _).2 (Or.inl e)
    · exact (signed_cons _ _ _ _).2 (Or.inr (Or.inl e))
  obtain ⟨final, built, lift⟩ := (Built.start (all := 255) (seed := rep :: frontierInputs)).extend
    packed (add_inclusion hr' hx)
  have ht := lift _ hm
  refine ⟨final, by simpa using built, ?_⟩
  rcases htarget with e | e
  · exact e ▸ ht
  · have hneg := signed_contains_neg ht
    simpa only [e, show neg 255 232 = 23 by decide] using hneg

theorem no_five_using_reps
    (block : ∀ rep ∈ orbitReps, ∀ k ≤ 4, search 255 true 23 k (rep :: frontierInputs) = false)
    {n : Nat} {bank : List Nat} (hn : n ≤ 5)
    (built : Built 255 frontierInputs n bank) (goalIn : 23 ∈ signedInputs 255 bank) : False := by
  obtain ⟨k, hk, out, walk, incl⟩ := built.simulated
  have hgoal := incl 23 goalIn
  cases walk with
  | done =>
    exact (show 23 ∉ signedInputs 255 frontierInputs by decide +kernel) hgoal
  | @add _ _ steps first hfirst tail =>
    have orbit := (List.all_eq_true.mp everyFirstHasOrbit) first hfirst
    obtain ⟨marks, _, horbit⟩ := List.any_eq_true.mp orbit
    obtain ⟨rep, hrep, hw⟩ := List.any_eq_true.mp horbit
    obtain ⟨final, normalized, finGoal⟩ := move_to_rep hw tail hgoal
    obtain ⟨count, hcount, last, walk, lift⟩ := normalized.simulated
    have hr := frontierBound
    have hm : ∀ x ∈ orbitReps, x ∈ moves 255 true frontierInputs := by
      intro x hx
      have full : orbitReps.all ((moves 255 true frontierInputs).contains ·) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp ((List.all_eq_true.mp full) x hx)
    have result := walk.checked (bounded_cons hr (hm rep hrep)) (lift 23 finGoal)
    exact Bool.false_ne_true ((block rep hrep count (by omega)).symm.trans result)

end PEqualNP.Outside.V_meta_71225__k9_aux.Reflect

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Reflect

open PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck

private theorem empty_in_signed (all : Nat) (bank : List Nat) :
    0 ∈ signedInputs all bank := by simp [signedInputs, unsignedInputs]

private theorem getD_in_signed {values bank : List Nat} {all : Nat} (incl : ∀ x ∈ values, x ∈ signedInputs all bank) (i : Nat) :
    values.getD i 0 ∈ signedInputs all bank := by
  by_cases hi : i < values.length
  · apply incl
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)]
    exact empty_in_signed all bank

private theorem bounded_add {all a b : Nat} {bank : List Nat}
    (h : Bounded all bank) (ha : a ∈ signedInputs all bank) (hb : b ∈ signedInputs all bank) :
    Bounded all ((a &&& b) :: bank) := by
  have pair : (a &&& b) &&& all = a &&& b := by rw [Nat.and_assoc, h b hb]
  intro x hx
  rcases (signed_cons _ _ _ _).1 hx with rfl | rfl | hx
  · exact pair
  · exact signed_bounded pair
  · exact h _ hx

private theorem built_bounded {all n : Nat} {seed bank : List Nat}
    (build : Built all seed n bank) (h : Bounded all seed) : Bounded all bank := by
  induction build with
  | start => exact h
  | add prev ha hb ih => exact bounded_add ih ha hb

private theorem demorgan {all a b : Nat}
    (ha : a &&& all = a) (hb : b &&& all = b) :
    neg all ((neg all a) &&& (neg all b)) = (a ||| b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ea := congrArg (fun w : Nat => w.testBit i) ha
  have eb := congrArg (fun w : Nat => w.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [neg, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases hm : all.testBit i <;> cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all

private theorem add_op {all s : Nat} {seed bank : List Nat} (op : Op)
    (hseed : Bounded all seed) (hbuild : Built all seed s bank)
    (ha : a ∈ signedInputs all bank) (hb : b ∈ signedInputs all bank) :
    ∃ next, Built all seed (s+1) next ∧
      (∀ x ∈ signedInputs all bank, x ∈ signedInputs all next) ∧
      op.run a b ∈ signedInputs all next := by
  cases op with
  | conj =>
    exact ⟨_, .add hbuild ha hb,
      fun _ h => (signed_cons _ _ _ _).2 (Or.inr (Or.inr h)),
      (signed_cons _ _ _ _).2 (Or.inl rfl)⟩
  | disj =>
    have hbnd := built_bounded hbuild hseed
    have hc := demorgan (hbnd a ha) (hbnd b hb)
    exact ⟨_, .add hbuild (signed_contains_neg ha) (signed_contains_neg hb),
      fun _ h => (signed_cons _ _ _ _).2 (Or.inr (Or.inr h)),
      (signed_cons _ _ _ _).2 (Or.inr (Or.inl hc.symm))⟩

def valuesAfter (gates : List Gate) (values : List Nat) : List Nat :=
  gates.foldl (fun before gate => before ++ [gate.run before]) values

private def freshCost : List Gate → List Nat → Nat
  | [], _ => 0
  | gate :: tail, values =>
    let word := gate.run values
    (if values.contains word then 0 else 1) + freshCost tail (values ++ [word])

private theorem simulate_values {all : Nat} {seed : List Nat} (hseed : Bounded all seed)
    (gates : List Gate) : ∀ s values bank, Built all seed s bank →
      (∀ w ∈ values, w ∈ signedInputs all bank) →
      ∃ next, Built all seed (s + freshCost gates values) next ∧
        ∀ w ∈ valuesAfter gates values, w ∈ signedInputs all next := by
  induction gates with
  | nil => intro s values bank hb hi; exact ⟨bank, by simpa [freshCost] using hb, hi⟩
  | cons g gs ih =>
    intro s values bank hb hi
    let word := g.run values
    by_cases wordIn : word ∈ values
    · have cached : values.contains (g.run values) = true := List.contains_iff_mem.mpr wordIn
      have nextIncl : ∀ w ∈ values ++ [word], w ∈ signedInputs all bank := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hi w hw
        · rw [List.mem_singleton.mp hw]; exact hi word wordIn
      simpa only [freshCost, valuesAfter, List.foldl_cons, cached, if_true, zero_add] using
        ih s (values ++ [word]) bank hb nextIncl
    · have unseen : values.contains (g.run values) = false :=
        Bool.eq_false_iff.mpr (fun h => wordIn (List.contains_iff_mem.mp h))
      obtain ⟨next, hb', carry, hword⟩ := add_op g.op hseed hb (getD_in_signed hi g.lhs) (getD_in_signed hi g.rhs)
      have nextIncl : ∀ w ∈ values ++ [word], w ∈ signedInputs all next := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact carry w (hi w hw)
        · rw [List.mem_singleton.mp hw]; exact hword
      simpa only [freshCost, valuesAfter, List.foldl_cons, unseen, Bool.false_eq_true, ite_false, Nat.add_assoc] using
        ih (s + 1) (values ++ [word]) next hb' nextIncl

def lowOrder : List Nat := [4, 5, 6, 0, 7, 1, 2, 3]

theorem no_five_on_low_rows
    (block : ∀ rep ∈ orbitReps, ∀ k ≤ 4, search 255 true 23 k (rep :: frontierInputs) = false)
    {n : Nat} {bank : List Nat} (hn : n ≤ 5)
    (built : Built 255 lowInputs n bank) (h : 15 ∈ signedInputs 255 bank) : False := by
  have hfull : pack lowOrder 255 = 255 := by decide +kernel
  have hseed : lowInputs.map (pack lowOrder) = frontierInputs := by decide +kernel
  have hout : pack lowOrder 15 = 232 := by decide +kernel
  have next := built.pack lowOrder
  have available := pack_avail (marks := lowOrder) h
  simp only [hfull, hseed] at next
  simp only [hfull, hout] at available
  have negOut := signed_contains_neg available
  rw [show neg 255 232 = 23 by decide] at negOut
  exact no_five_using_reps block hn next negOut

private theorem lowInputs_bounded : Bounded 255 lowInputs := by
  have h : (signedInputs 255 lowInputs).all (fun w => (w &&& 255) == w) = true := by
    decide +kernel
  intro w hw
  exact Nat.beq_eq.mp ((List.all_eq_true.mp h) w hw)

private theorem lowValues_reached (gates : List Gate) :
    ∃ bank, Built 255 lowInputs (freshCost gates lowInputs) bank ∧
      ∀ w ∈ lowTrace gates, w ∈ signedInputs 255 bank := by
  have initial : ∀ w ∈ lowInputs, w ∈ signedInputs 255 lowInputs := by
    intro w hw
    simp [signedInputs, unsignedInputs, hw]
  simpa only [Nat.zero_add, valuesAfter, lowTrace] using
    simulate_values lowInputs_bounded gates 0 lowInputs lowInputs Built.start initial

theorem low_rows_need_six
    (block : ∀ rep ∈ orbitReps, ∀ k ≤ 4, search 255 true 23 k (rep :: frontierInputs) = false)
    (gates : List Gate) (hout : 15 ∈ lowTrace gates) : 6 ≤ freshCost gates lowInputs := by
  obtain ⟨bank, trail, goals⟩ := lowValues_reached gates
  by_contra h
  exact no_five_on_low_rows block (by omega) trail (goals 15 hout)

private theorem fresh_cost_le (gates : List Gate) (values : List Nat) :
    freshCost gates values ≤ gates.length := by
  induction gates generalizing values with
  | nil => rfl
  | cons g gs ih =>
    simp only [freshCost, List.length_cons]
    have h := ih (values ++ [g.run values])
    split <;> omega

def orderedTrace : List Gate → Nat → Prop
  | [], _ => True
  | gate :: rest, wires =>
    gate.lhs ≤ gate.rhs ∧ gate.rhs < wires ∧ orderedTrace rest (wires+1)

private theorem fresh_of_cost {gates : List Gate} {values : List Nat}
    (ordered : orderedTrace gates values.length) (eq : freshCost gates values = gates.length) :
    freshTrace gates values := by
  induction gates generalizing values with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨hlt, hbound, hnext⟩ := ordered
    have h := fresh_cost_le gs (values ++ [g.run values])
    have hm : g.run values ∉ values := by
      intro present
      have hc := List.contains_iff_mem.mpr present
      simp only [freshCost, List.length_cons, hc, if_true, zero_add] at eq
      omega
    have hb : values.contains (g.run values) = false := by
      exact Bool.eq_false_iff.mpr (fun h => hm (List.contains_iff_mem.mp h))
    simp only [freshCost, List.length_cons, hb, Bool.false_eq_true, ite_false] at eq
    have distinct : g.lhs ≠ g.rhs := by
      intro equal
      apply hm
      have same : g.run values = values.getD g.rhs 0 := by
        cases hop : g.op <;> simp [Gate.run, Op.run, equal, hop]
      rw [same, List.getD_eq_getElem _ _ hbound]
      exact List.getElem_mem hbound
    exact ⟨Nat.lt_of_le_of_ne hlt distinct, hbound, hm, ih (by simpa using hnext) (by omega)⟩

theorem six_low_gates_are_fresh
    (block : ∀ rep ∈ orbitReps, ∀ k ≤ 4, search 255 true 23 k (rep :: frontierInputs) = false)
    (gates : List Gate) (hlen : gates.length = 6)
    (ordered : orderedTrace gates lowInputs.length) (hout : 15 ∈ lowTrace gates) :
    freshTrace gates lowInputs := by
  have upper := fresh_cost_le gates lowInputs
  have lower := low_rows_need_six block gates hout
  exact fresh_of_cost ordered (by omega)

theorem values_push_length (gates : List Gate) (values : List Nat) :
    (valuesAfter gates values).length = values.length + gates.length := by
  induction gates generalizing values with
  | nil => simp [valuesAfter]
  | cons g gs ih =>
    change (valuesAfter gs (values ++ [g.run values])).length = _
    rw [ih]
    simp
    omega

private theorem values_keep_prefix (gates : List Gate) (values : List Nat) :
    ∃ later, valuesAfter gates values = values ++ later := by
  induction gates generalizing values with
  | nil => exact ⟨[], by simp [valuesAfter]⟩
  | cons g gs ih =>
    obtain ⟨later, h⟩ := ih (values ++ [g.run values])
    exact ⟨g.run values :: later, by simpa only [valuesAfter, List.foldl_cons, List.append_assoc,
      List.singleton_append] using h⟩

private theorem low_prefix_same (gates : List Gate) (cut : Nat) :
    ∃ later, lowTrace gates = lowTrace (gates.take cut) ++ later := by
  have split : gates.take cut ++ gates.drop cut = gates := List.take_append_drop cut gates
  obtain ⟨later, he⟩ := values_keep_prefix (gates.drop cut) (lowTrace (gates.take cut))
  exact ⟨later, by simpa only [valuesAfter, lowTrace, ← List.foldl_append, split] using he⟩

theorem low_output_is_last
    (block : ∀ rep ∈ orbitReps, ∀ k ≤ 4, search 255 true 23 k (rep :: frontierInputs) = false)
    (gates : List Gate) (hlen : gates.length = 6) (wire : Nat) (hwire : wire < 10)
    (hout : (lowTrace gates).getD wire 0 = 15) : wire = 9 := by
  by_contra hlast
  have hshort : (gates.take 5).length = 5 := by simp [List.length_take, hlen]
  have hprefixLen : (lowTrace (gates.take 5)).length = 9 := by
    change (valuesAfter (gates.take 5) lowInputs).length = 9
    rw [values_push_length, hshort]
    decide +kernel
  have hbefore : wire < (lowTrace (gates.take 5)).length := by omega
  obtain ⟨rest, he⟩ := low_prefix_same gates 5
  rw [he, List.getD_append _ _ _ _ hbefore] at hout
  have hm : 15 ∈ lowTrace (gates.take 5) := by
    rw [← hout, List.getD_eq_getElem _ _ hbefore]
    exact List.getElem_mem hbefore
  have hneed := low_rows_need_six block _ hm
  have hcost := fresh_cost_le (gates.take 5) lowInputs
  omega

theorem low_last_uses_fifth
    (block : ∀ rep ∈ orbitReps, ∀ k ≤ 4, search 255 true 23 k (rep :: frontierInputs) = false)
    (gates : List Gate) (hlen : gates.length = 6)
    (ordered : orderedTrace gates lowInputs.length) (hout : (lowTrace gates).getD 9 0 = 15) :
    ∃ last, gates.getLast? = some last ∧ last.rhs = 8 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, rfl⟩ := PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck.six_gates hlen
  refine ⟨g6, rfl, ?_⟩
  let before := lowTrace [g1, g2, g3, g4]
  let extra := g5.run before
  have hbound : g6.lhs ≤ g6.rhs ∧ g6.rhs < 9 := by
    rcases ordered with ⟨_, _, _, _, _, _, _, _, _, _, le, lt, _⟩
    exact ⟨le, lt⟩
  have hbLen : before.length = 8 := by
    change (valuesAfter [g1, g2, g3, g4] lowInputs).length = 8
    rw [values_push_length]
    rfl
  have last : g6.run (before ++ [extra]) = 15 := by
    change ((before ++ [extra]) ++ [g6.run (before ++ [extra])]).getD 9 0 = 15 at hout
    have n : (before ++ [extra]).length = 9 := by simp [hbLen]
    have e : ((before ++ [extra]) ++ [g6.run (before ++ [extra])]).getD 9 0 =
        g6.run (before ++ [extra]) := by
      rw [← n]
      exact PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck.getD_snoc _ _
    exact e.symm.trans hout
  by_contra omitted
  have hi : g6.lhs < before.length := by omega
  have hj : g6.rhs < before.length := by omega
  have same : g6.run (before ++ [extra]) = g6.run before := by
    simp only [Gate.run, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]
  have value : g6.run before = 15 := same.symm.trans last
  have hm : 15 ∈ lowTrace [g1, g2, g3, g4, g6] := by
    change 15 ∈ before ++ [g6.run before]
    simp [value]
  have need := low_rows_need_six block _ hm
  have cost := fresh_cost_le [g1, g2, g3, g4, g6] lowInputs
  simp only [List.length_cons, List.length_nil] at cost
  omega

end PEqualNP.Outside.V_meta_71225__k9_aux.Reflect

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Composition

open PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open ChargedRestriction

private theorem nonconstant_again (C : Circuit)
    (eval : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = !(swapped x)) (b : Bool) :
    ∃ y z : Fin 4 → Bool, C.eval (List.ofFn (Fin.snoc y b)) ≠ C.eval (List.ofFn (Fin.snoc z b)) := by
  cases b
  · exact ⟨fun _ => false, fun i => (7 : Nat).testBit i.val, by simp only [eval]; decide +kernel⟩
  · exact ⟨fun _ => false, fun i => (4 : Nat).testBit i.val, by simp only [eval]; decide +kernel⟩

private theorem complement_cofactor_needs_six (signed : ¬ Signed.Reaches 5 Signed.target)
    (D : Circuit) (ok : FanInTwo D)
    (evaluate : ∀ x : Fin 4 → Bool, D.eval (List.ofFn x) = !(Signed.fn4 x)) :
    6 ≤ D.gates.length := by
  have table : ∀ r : Fin 16, (!(Signed.fn4 (Signed.row r))) = (65152 : Nat).testBit r.val := by
    decide +kernel
  have reaches := Signed.reaches_table_of_circuit ok 65152
    (fun r => (evaluate (Signed.row r)).trans (table r))
  have count := Signed.binaryCount_add_notCount D ok
  change Signed.binaryCount D.gates + _ = D.gates.length at count
  by_contra hshort
  obtain ⟨k, bank, hk, trail, result⟩ := reaches
  have htarget := Signed.avail_compl result
  exact signed ⟨k, bank, by omega, trail,
    by simpa only [show Signed.compl (65152 &&& Signed.full) = Signed.target by decide +kernel] using htarget⟩

private theorem restrictIndexWitness (C : Circuit)
    (ok : ∀ g ∈ C.gates, NOk g)
    (eval : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = !(swapped x)) :
    let acc := elim 4 C.gates (start 4)
    ∃ j, acc.1.getD C.output (Stat.const false) = Stat.wire j ∧
      ∀ y : Fin 4 → Bool, (⟨acc.2, j⟩ : Circuit).eval (List.ofFn y) = !(Signed.fn4 y) := by
  dsimp only
  let acc := elim 4 C.gates (start 4)
  have hv : ∀ y : Fin 4 → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) =
        !(Signed.fn4 y) := by
    intro y
    have inv := inv_elim 4 (List.ofFn y) (by simp) C.gates (List.ofFn y ++ [false])
      (start 4) (fun g hg => (ok g hg).1) (inv_init 4 false y)
    have equal := (inv.2 C.output).2
    rw [← ofFn_snoc 4 y false] at equal
    change (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) =
      C.eval (List.ofFn (Fin.snoc y false)) at equal
    rw [equal, eval, swappedExact]
  cases h : acc.1.getD C.output (Stat.const false) with
  | const b =>
    exfalso
    obtain ⟨y, z, hnc⟩ := nonconstant_again C eval false
    apply hnc
    rw [eval, eval, swappedExact, swappedExact]
    have hy := hv y
    have hz := hv z
    simp only [h, Stat.val] at hy hz
    exact hy.symm.trans hz
  | wire j =>
    refine ⟨j, rfl, fun y => ?_⟩
    change (wiresFrom acc.2 (List.ofFn y)).getD j false = _
    simpa only [h, Stat.val] using hv y

theorem tight_monotone_low (signed : ¬ Signed.Reaches 5 Signed.target)
    (C : Circuit) (size : C.size ≤ 7) (ok : ∀ g ∈ C.gates, NOk g)
    (eval : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = !(swapped x)) :
    let acc := elim 4 C.gates (start 4)
    C.gates.length = 7 ∧ acc.2.length = 6 ∧
      (∃ g ∈ C.gates, 4 ∈ g.inputs) ∧
      ∃ j, acc.1.getD C.output (Stat.const false) = Stat.wire j ∧
        ∀ y : Fin 4 → Bool, (⟨acc.2, j⟩ : Circuit).eval (List.ofFn y) = !(Signed.fn4 y) := by
  dsimp only
  let acc := elim 4 C.gates (start 4)
  obtain ⟨j, hstatus, hval⟩ := restrictIndexWitness C ok eval
  have hfan : FanInTwo (⟨acc.2, j⟩ : Circuit) := elim_ok 4 C.gates _ (by simp [start])
  have hlow : 6 ≤ acc.2.length := complement_cofactor_needs_six signed _ hfan hval
  have hread : ∃ g ∈ C.gates, 4 ∈ g.inputs := by
    by_contra hnone
    push Not at hnone
    have hout : C.output ≠ 4 := by
      intro he
      rw [he, fixed_status] at hstatus
      cases hstatus
    obtain ⟨x, hx⟩ := swappedLastMatters
    apply hx
    have hs := (agree_wiresFrom (Function.update x (Fin.last 4) (!x (Fin.last 4))) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have hi : k ≠ Fin.last 4 := fun e => supp_noread 4 C.gates (inputSupps 5)
          hnone (inputSupps_noread 4) C.output hout (e ▸ hk)
        exact Function.update_of_ne hi _ _)
    change C.eval (List.ofFn _) = C.eval (List.ofFn x) at hs
    exact Bool.not_inj (by simpa only [eval] using hs)
  have hdrop := elim_len_lt 4 4 C.gates (start 4) ok
    (by decide) ⟨false, fixed_status 4 []⟩ hread
  change acc.2.length + 1 ≤ 0 + C.gates.length at hdrop
  change C.gates.length ≤ 7 at size
  have hlen : C.gates.length = 7 := by omega
  have hlen2 : acc.2.length = 6 := by omega
  exact ⟨hlen, hlen2, hread, j, hstatus, hval⟩

end PEqualNP.Outside.V_meta_71225__k9_aux.Composition

namespace PEqualNP.Outside.V_meta_71225__k9_aux.MaskExecution

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.Helpers

def runGate (all : Nat) (bank : List Nat) (g : Gate) : Nat :=
  let operands := g.inputs.map fun w => bank.getD w 0
  match g.op with
  | .and => operands.foldr (· &&& ·) all
  | .or => operands.foldr (· ||| ·) 0
  | _ => 0

def wires (all : Nat) (gates : List Gate) (bank : List Nat) : List Nat :=
  gates.foldl (fun old g => old ++ [runGate all old g]) bank

private theorem getD_bits (bank : List Nat) (slot row : Nat) :
    ((bank.map fun word => word.testBit row).getD slot false) = (bank.getD slot 0).testBit row := by
  by_cases h : slot < bank.length
  · have hm : slot < (bank.map fun word => word.testBit row).length := by simpa using h
    rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]
    simp

private theorem fold_and_bit (all row : Nat) (active : all.testBit row = true) (args : List Nat) :
    (args.foldr (· &&& ·) all).testBit row = (args.map fun m => m.testBit row).all id := by
  induction args with
  | nil => exact active
  | cons head rest ih => simp [Nat.testBit_and, ih]

private theorem fold_or_bit (row : Nat) (args : List Nat) :
    (args.foldr (· ||| ·) 0).testBit row = (args.map fun m => m.testBit row).any id := by
  induction args with
  | nil => simp
  | cons head rest ih => simp [Nat.testBit_or, ih]

theorem runGate_bits {all row : Nat} (active : all.testBit row = true)
    (bank : List Nat) (g : Gate) (op : g.op = GateOp.and ∨ g.op = GateOp.or) :
    (runGate all bank g).testBit row =
      g.op.eval (g.inputs.map fun w => (bank.map fun m => m.testBit row).getD w false) := by
  have h := List.map_congr_left (l := g.inputs) fun w _ => getD_bits bank w row
  rw [h]
  rcases op with hand | hor
  · rw [runGate, hand, GateOp.eval, fold_and_bit all row active, List.map_map]
    rfl
  · rw [runGate, hor, GateOp.eval, fold_or_bit, List.map_map]
    rfl

theorem wires_bits {all row : Nat} (active : all.testBit row = true) (gates : List Gate)
    (op : ∀ g ∈ gates, g.op = GateOp.and ∨ g.op = GateOp.or) (bank : List Nat) :
    (wires all gates bank).map (fun word => word.testBit row) =
      wiresFrom gates (bank.map fun word => word.testBit row) := by
  induction gates generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    change (wires all gs (bank ++ [runGate all bank g])).map (fun w => w.testBit row) = _
    rw [ih (fun g hg => op g (List.mem_cons_of_mem _ hg))]
    simp only [List.map_append, List.map_cons, List.map_nil, wiresFrom, List.foldl_cons]
    rw [runGate_bits active bank g (op g List.mem_cons_self)]

theorem output_bits {all row : Nat} (active : all.testBit row = true) (C : Circuit)
    (op : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or) (bank : List Nat) :
    ((wires all C.gates bank).getD C.output 0).testBit row =
      C.eval (bank.map fun word => word.testBit row) := by
  rw [← getD_bits, wires_bits active C.gates op bank]
  rfl

def bounded (all : Nat) (word : Nat) : Prop := ∀ i, all.testBit i = false → word.testBit i = false

theorem getD_bounded {all : Nat} {bank : List Nat}
    (hb : ∀ w ∈ bank, bounded all w) (index : Nat) : bounded all (bank.getD index 0) := by
  by_cases h : index < bank.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hb _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [bounded]

private theorem eval_bounded {all : Nat} {bank : List Nat} (hb : ∀ w ∈ bank, bounded all w)
    (g : Gate) : bounded all (runGate all bank g) := by
  intro row hrow
  have hargs : ∀ v ∈ g.inputs.map (fun k => bank.getD k 0), v.testBit row = false := by
    rintro v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    exact getD_bounded hb k row hrow
  cases e : g.op with
  | and =>
    rw [runGate, e]
    generalize g.inputs.map (fun k => bank.getD k 0) = args at hargs ⊢
    induction args with
    | nil => exact hrow
    | cons a rest ih => simp [Nat.testBit_and, hargs a List.mem_cons_self]
  | or =>
    rw [runGate, e]
    generalize g.inputs.map (fun k => bank.getD k 0) = args at hargs ⊢
    induction args with
    | nil => simp
    | cons a rest ih =>
      simp [Nat.testBit_or, hargs a List.mem_cons_self,
        ih (fun v hv => hargs v (List.mem_cons_of_mem _ hv))]
  | not => simp [runGate, e]
  | mod _ => simp [runGate, e]
  | maj => simp [runGate, e]

theorem wire_bank_bounded {all : Nat} (gates : List Gate) (bank : List Nat)
    (hb : ∀ w ∈ bank, bounded all w) : ∀ w ∈ wires all gates bank, bounded all w := by
  induction gates generalizing bank with
  | nil => exact hb
  | cons g gs ih =>
    change ∀ w ∈ wires all gs (bank ++ [runGate all bank g]), bounded all w
    apply ih
    intro w hw
    rcases List.mem_append.mp hw with old | fresh
    · exact hb w old
    · rw [List.mem_singleton.mp fresh]
      exact eval_bounded hb g

theorem output_bounded {all : Nat} (C : Circuit) (bank : List Nat)
    (hb : ∀ w ∈ bank, bounded all w) : bounded all ((wires all C.gates bank).getD C.output 0) :=
  getD_bounded (wire_bank_bounded C.gates bank hb) C.output

end PEqualNP.Outside.V_meta_71225__k9_aux.MaskExecution

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Composition

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck

private def sampleBits (rows : List Nat) (r : Nat) : Fin 4 → Bool :=
  fun i => (rows.getD r 0).testBit i.val

def rawHighInputs : List Nat := highInputs ++ [7]

private theorem high_input_rows : ∀ r : Fin 3,
    (7 : Nat).testBit r.val = true ∧
    rawHighInputs.map (fun w => w.testBit r.val) = List.ofFn (Fin.snoc (sampleBits highRows r) true) ∧
    (!(swapped (Fin.snoc (sampleBits highRows r) true))) = highTarget.testBit r.val := by
  decide +kernel

private theorem low_input_rows : ∀ r : Fin 8,
    (255 : Nat).testBit r.val = true ∧
    lowInputs.map (fun w => w.testBit r.val) = List.ofFn (sampleBits lowRows r) ∧
    (!(Signed.fn4 (sampleBits lowRows r))) = lowTarget.testBit r.val := by
  decide +kernel

theorem high_word (C : Circuit)
    (op : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hev : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = !(swapped x)) :
    (MaskExecution.wires 7 C.gates rawHighInputs).getD C.output 0 = highTarget := by
  have hb : (rawHighInputs.all (fun w => (w &&& 7) == w)) = true := by decide +kernel
  have hwords : ∀ w ∈ rawHighInputs, MaskExecution.bounded 7 w := by
    intro w hw row hrow
    have equal := Nat.beq_eq.mp (List.all_eq_true.mp hb w hw)
    have eqbit := congrArg (fun x : Nat => x.testBit row) equal
    simp only [Nat.testBit_and, hrow, Bool.and_false] at eqbit
    exact eqbit.symm
  apply Nat.eq_of_testBit_eq
  intro row
  by_cases hr : row < 3
  · obtain ⟨active, hrow, wanted⟩ := high_input_rows ⟨row, hr⟩
    rw [MaskExecution.output_bits active C op rawHighInputs, hrow, hev, wanted]
  · have hnon : (7 : Nat).testBit row = false := by
      change (2 ^ 3 - 1 : Nat).testBit row = false
      rw [Nat.testBit_two_pow_sub_one]
      simp [hr]
    have hc := MaskExecution.output_bounded C rawHighInputs hwords row hnon
    have ht : highTarget.testBit row = false := by
      have hmask : highTarget &&& 7 = highTarget := by decide
      have hbit := congrArg (fun x : Nat => x.testBit row) hmask
      simpa only [Nat.testBit_and, hnon, Bool.and_false] using hbit.symm
    exact hc.trans ht.symm

theorem low_word (C : Circuit)
    (op : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hev : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = !(Signed.fn4 x)) :
    (MaskExecution.wires 255 C.gates lowInputs).getD C.output 0 = lowTarget := by
  have hb : (lowInputs.all (fun w => (w &&& 255) == w)) = true := by decide +kernel
  have hwords : ∀ w ∈ lowInputs, MaskExecution.bounded 255 w := by
    intro w hw row hrow
    have equal := Nat.beq_eq.mp (List.all_eq_true.mp hb w hw)
    have eqbit := congrArg (fun x : Nat => x.testBit row) equal
    simp only [Nat.testBit_and, hrow, Bool.and_false] at eqbit
    exact eqbit.symm
  apply Nat.eq_of_testBit_eq
  intro row
  by_cases hr : row < 8
  · obtain ⟨active, hrow, wanted⟩ := low_input_rows ⟨row, hr⟩
    rw [MaskExecution.output_bits active C op lowInputs, hrow, hev, wanted]
  · have hnon : (255 : Nat).testBit row = false := by
      change (2 ^ 8 - 1 : Nat).testBit row = false
      rw [Nat.testBit_two_pow_sub_one]
      simp [hr]
    have hc := MaskExecution.output_bounded C lowInputs hwords row hnon
    have ht : lowTarget.testBit row = false := by
      have hmask : lowTarget &&& 255 = lowTarget := by decide
      have hbit := congrArg (fun x : Nat => x.testBit row) hmask
      simpa only [Nat.testBit_and, hnon, Bool.and_false] using hbit.symm
    exact hc.trans ht.symm

end PEqualNP.Outside.V_meta_71225__k9_aux.Composition

namespace PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers PEqualNP.CircuitLowerBounds

theorem simplify_emission_pair {g emitted : Gate} {m : Nat} {status : Nat → Stat}
    (hmono : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2)
    (hemit : (simplify g.op m (g.inputs.map status)).1 = some emitted) :
    ∃ i j a b, g.inputs = [i, j] ∧ status i = .wire a ∧ status j = .wire b ∧
      emitted = ⟨g.op, [a, b]⟩ ∧ (simplify g.op m (g.inputs.map status)).2 = .wire m := by
  rcases g with ⟨op, ins⟩
  change op = .and ∨ op = .or at hmono
  change ins.length ≤ 2 at hlen
  change (simplify op m (ins.map status)).1 = some emitted at hemit
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · rcases hmono with rfl | rfl <;> simp [simplify, simpAnd, simpOr] at hemit
  · rcases hmono with rfl | rfl <;> cases hi : status i <;>
      simp [simplify, simpAnd, simpOr, hi] at hemit
  · simp only [List.map_cons, List.map_nil] at hemit
    generalize hi : status i = si at hemit
    generalize hj : status j = sj at hemit
    rcases hmono with rfl | rfl <;> cases si <;> cases sj <;>
      simp [simplify, simpAnd, simpOr] at hemit <;>
      exact ⟨i, j, _, _, rfl, hi, hj, hemit.symm,
        by simp [simplify, simpAnd, simpOr, hi, hj]⟩
  · simp only [List.length_cons] at hlen
    omega

def emissionPairMarkedGate (op : MonotoneCheck.Op) (qWire i j a b : Nat) :
    MonotoneCheck.MarkedGate :=
  if a ≤ b then ⟨⟨op, a, b⟩, i == qWire, j == qWire⟩
  else ⟨⟨op, b, a⟩, j == qWire, i == qWire⟩

theorem emissionPairMarkedGate_valid {op : MonotoneCheck.Op} {status : Nat → Stat}
    {qWire i j a b mark : Nat} (hi : status i = .wire a) (hj : status j = .wire b)
    (hq : status qWire = .wire mark) : (emissionPairMarkedGate op qWire i j a b).Valid mark := by
  have source_eq (k r : Nat) (hk : status k = .wire r)
      (hflag : (k == qWire) = true) : r = mark := by
    have he : k = qWire := by simpa using hflag
    rw [he, hq] at hk
    exact (Stat.wire.inj hk).symm
  unfold emissionPairMarkedGate
  split
  · exact ⟨source_eq i a hi, source_eq j b hj⟩
  · exact ⟨source_eq j b hj, source_eq i a hi⟩

end PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

namespace PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

open MonotoneCheck

structure HighAlignment (q mark : Nat) (status : List Stat) (old bank : List Nat) : Prop where
  length_eq : status.length = old.length
  lookup : ∀ i w, status.getD i (Stat.const false) = Stat.wire w →
    w < bank.length ∧ (i = q → w = mark) ∧
    old.getD i 0 = markedOperand bank w (i == q)

private theorem matching_old_wire {q mark : Nat} {status : List Stat} {old bank : List Nat}
    (aligned : HighAlignment q mark status old bank) {i w : Nat}
    (h : status.getD i (Stat.const false) = Stat.wire w) : i < old.length := by
  rw [← aligned.length_eq]
  by_contra hc
  rw [List.getD_eq_default _ _ (by omega)] at h
  cases h

theorem HighAlignment.append_wire {q mark word : Nat} {status : List Stat} {old bank : List Nat}
    (h : HighAlignment q mark status old bank) (noreader : old.length ≠ q) :
    HighAlignment q mark (status ++ [Stat.wire bank.length]) (old ++ [word]) (bank ++ [word]) := by
  refine ⟨by simp [h.length_eq], ?_⟩
  intro i w hw
  by_cases latest : i = old.length
  · subst i
    rw [getD_snoc_len _ _ _ _ h.length_eq] at hw
    have eq : w = bank.length := (Stat.wire.inj hw).symm
    subst w
    refine ⟨by simp, fun eq => False.elim (noreader eq), ?_⟩
    have he : (old.length == q) = false := Bool.eq_false_iff.mpr (fun e => noreader (Nat.beq_eq.mp e))
    simp only [markedOperand, he, getD_snoc_len _ _ _ _ rfl, Bool.false_eq_true, ite_false]
  · have oldslot : i ≠ status.length := by simpa [h.length_eq] using latest
    rw [getD_snoc_ne _ _ _ _ oldslot] at hw
    obtain ⟨bound, marked, equal⟩ := h.lookup i w hw
    refine ⟨by simp; omega, marked, ?_⟩
    rw [getD_snoc_ne _ _ _ _ latest, equal]
    have keep : (bank ++ [word]).getD w 0 = bank.getD w 0 :=
      getD_snoc_ne _ _ _ _ (by omega)
    simp only [markedOperand, keep]

theorem HighAlignment.append_reader {q mark : Nat} {status : List Stat} {old bank : List Nat}
    (h : HighAlignment q mark status old bank) (reader : old.length = q) (hm : mark < bank.length) :
    HighAlignment q mark (status ++ [Stat.wire mark]) (old ++ [7]) bank := by
  refine ⟨by simp [h.length_eq], ?_⟩
  intro i w hw
  by_cases latest : i = q
  · subst i
    rw [getD_snoc_len _ _ _ _ (h.length_eq.trans reader)] at hw
    have eq : w = mark := (Stat.wire.inj hw).symm
    subst w
    refine ⟨hm, fun _ => rfl, ?_⟩
    rw [getD_snoc_len _ _ _ _ reader]
    simp [markedOperand]
  · rw [getD_snoc_ne _ _ _ _ (by rw [h.length_eq, reader]; exact latest)] at hw
    obtain ⟨bound, marked, eq⟩ := h.lookup i w hw
    exact ⟨bound, marked, (getD_snoc_ne _ _ _ _ (by rw [reader]; exact latest)).trans eq⟩

theorem emission_marks_valid {q mark : Nat} {status : List Stat} {old bank : List Nat}
    (h : HighAlignment q mark status old bank) (op : Op) {i j a b : Nat}
    (hleft : status.getD i (Stat.const false) = Stat.wire a)
    (hright : status.getD j (Stat.const false) = Stat.wire b) :
    (emissionPairMarkedGate op q i j a b).Valid mark := by
  obtain ⟨_, hma, _⟩ := h.lookup i a hleft
  obtain ⟨_, hmb, _⟩ := h.lookup j b hright
  unfold emissionPairMarkedGate
  split
  · exact ⟨fun e => hma (Nat.beq_eq.mp e), fun e => hmb (Nat.beq_eq.mp e)⟩
  · exact ⟨fun e => hmb (Nat.beq_eq.mp e), fun e => hma (Nat.beq_eq.mp e)⟩

theorem emission_marks_value {q mark : Nat} {status : List Stat} {old bank : List Nat}
    (h : HighAlignment q mark status old bank) (op : Op) {i j a b : Nat}
    (hleft : status.getD i (Stat.const false) = Stat.wire a)
    (hright : status.getD j (Stat.const false) = Stat.wire b) :
    (emissionPairMarkedGate op q i j a b).runHigh bank = op.run (old.getD i 0) (old.getD j 0) := by
  obtain ⟨_, _, ha⟩ := h.lookup i a hleft
  obtain ⟨_, _, hb⟩ := h.lookup j b hright
  unfold emissionPairMarkedGate
  split
  · simp only [MarkedGate.runHigh, ha, hb]
  · simp only [MarkedGate.runHigh, ha, hb]
    cases op <;> simp [Op.run, Nat.and_comm, Nat.or_comm]

end PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

namespace PEqualNP.Outside.V_meta_71225__k9_aux.MaskExecution

open PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader
open PEqualNP.CircuitLowerBounds

theorem bounded_mask {all word : Nat} (h : bounded all word) : word &&& all = word := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hb : all.testBit i
  · simp [h i hb]
  · simp

local instance : DecidableEq GateOp := lineDegreeGateOpDecEq

theorem pair_value {all : Nat} {bank : List Nat} {g : Gate} {i j : Nat}
    (hp : g.inputs = [i, j]) (hb : ∀ w ∈ bank, bounded all w)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) :
    runGate all bank g =
      (if g.op = GateOp.and then bank.getD i 0 &&& bank.getD j 0
        else bank.getD i 0 ||| bank.getD j 0) := by
  have last := bounded_mask (getD_bounded hb j)
  simp only [List.getD_eq_getElem?_getD] at last
  rcases hop with ha | ho
  · simp [runGate, hp, ha, last]
  · simp [runGate, hp, ho]

theorem runGate_bounded {all : Nat} {bank : List Nat}
    (hb : ∀ w ∈ bank, bounded all w) (g : Gate) : bounded all (runGate all bank g) :=
  eval_bounded hb g

end PEqualNP.Outside.V_meta_71225__k9_aux.MaskExecution

namespace PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

def sortedOf (small : MonotoneCheck.Gate) (large : Gate) : Prop :=
  (match small.op with | .conj => large.op = .and | .disj => large.op = .or) ∧
    (large.inputs = [small.lhs, small.rhs] ∨ large.inputs = [small.rhs, small.lhs])

def orderedSpan : List MonotoneCheck.MarkedGate → Nat → Prop
  | [], _ => True
  | first :: rest, width => first.toGate.lhs ≤ first.toGate.rhs ∧
      first.toGate.rhs < width ∧ orderedSpan rest (width+1)

private theorem within_sorted (p : MonotoneCheck.Op) (q i j : Nat) {a b width : Nat}
    (ha : a < width) (hb : b < width) :
    let t := (emissionPairMarkedGate p q i j a b).toGate
    t.lhs ≤ t.rhs ∧ t.rhs < width := by
  unfold emissionPairMarkedGate
  split <;> dsimp only <;> omega

private theorem related_sorted (p : MonotoneCheck.Op) (q i j a b : Nat) :
    sortedOf (emissionPairMarkedGate p q i j a b).toGate
      ⟨match p with | .conj => GateOp.and | .disj => GateOp.or, [a, b]⟩ := by
  cases p <;> unfold emissionPairMarkedGate <;> split <;> simp [sortedOf]

local instance : DecidableEq GateOp := lineDegreeGateOpDecEq

theorem emit_marked_span (n q mark : Nat) (gs : List Gate) :
    ∀ (acc : MonoReader.Acc) (old bank : List Nat),
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
      (elim n gs acc).2.length = acc.2.length + gs.length →
      HighAlignment q mark acc.1 old bank →
      (∀ w ∈ old, MaskExecution.bounded 7 w) →
      bank.length = n + acc.2.length →
      (old.length + gs.length ≤ q ∨ q < old.length) →
      ∃ (marked : List MonotoneCheck.MarkedGate) (plain : List Gate),
        List.Forall₂ (fun k g => sortedOf k.toGate g) marked plain ∧
        (elim n gs acc).2 = acc.2 ++ plain ∧ marked.length = gs.length ∧
        orderedSpan marked bank.length ∧
        (∀ k ∈ marked, k.Valid mark) ∧
        HighAlignment q mark (elim n gs acc).1 (MaskExecution.wires 7 gs old)
          (MonotoneCheck.markedHighRun marked bank) := by
  induction gs with
  | nil =>
    intro acc old bank _ _ aligned _ _ _
    exact ⟨[], [], .nil, by simp [elim], rfl, trivial, by simp, aligned⟩
  | cons g gs ih =>
    intro acc old bank hmono hfull aligned hb hwidth hq
    let step := simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))
    have hfirst := MonoReader.elim_full_step n acc [] g gs hfull
    change (elimStep n acc g).2.length = acc.2.length + 1 at hfirst
    have hnext : (elim n gs (elimStep n acc g)).2.length =
        (elimStep n acc g).2.length + gs.length := by
      rw [MonoReader.elim_cons_acc, List.length_cons] at hfull
      omega
    have emitted : ∃ out, step.1 = some out := by
      cases he : step.1 with
      | none =>
        change (acc.2 ++ step.1.toList).length = acc.2.length + 1 at hfirst
        simp [he] at hfirst
      | some out => exact ⟨out, rfl⟩
    obtain ⟨out, hout⟩ := emitted
    have hg := hmono g List.mem_cons_self
    obtain ⟨i, j, a, b, hins, ha, hb', houtgate, hwire⟩ :=
      simplify_emission_pair hg.1 hg.2 hout
    let op : MonotoneCheck.Op := if g.op = GateOp.and then .conj else .disj
    let encoded := emissionPairMarkedGate op q i j a b
    have equalRun : encoded.runHigh bank = MaskExecution.runGate 7 old g := by
      rw [emission_marks_value aligned op ha hb', MaskExecution.pair_value hins hb hg.1]
      rcases hg.1 with h | h <;> simp [op, h, MonotoneCheck.Op.run]
    have nextAlign : HighAlignment q mark (elimStep n acc g).1
        (old ++ [MaskExecution.runGate 7 old g]) (bank ++ [encoded.runHigh bank]) := by
      have hn : old.length ≠ q := by simp only [List.length_cons] at hq; omega
      rw [equalRun]
      change HighAlignment q mark (acc.1 ++ [step.2])
        (old ++ [MaskExecution.runGate 7 old g]) (bank ++ [MaskExecution.runGate 7 old g])
      change step.2 = Stat.wire (n + acc.2.length) at hwire
      rw [hwire, ← hwidth]
      exact aligned.append_wire hn
    have angle := aligned.lookup i a ha
    have angle' := aligned.lookup j b hb'
    have hsorted := within_sorted op q i j angle.1 angle'.1
    have hvalid := emission_marks_valid aligned op ha hb'
    have hplain : (elimStep n acc g).2 = acc.2 ++ [out] := by
      change acc.2 ++ step.1.toList = _
      rw [hout]
      rfl
    have hrel : sortedOf encoded.toGate out := by
      rw [houtgate]
      rcases hg.1 with hg' | hg' <;> simpa [encoded, op, hg'] using related_sorted op q i j a b
    obtain ⟨tail, rest, related, listEq, lengthEq, orderTail, validTail, finalAlign⟩ :=
      ih (elimStep n acc g) (old ++ [MaskExecution.runGate 7 old g])
        (bank ++ [encoded.runHigh bank])
        (fun g hg => hmono g (List.mem_cons_of_mem _ hg)) hnext nextAlign (by
          intro w hw
          rcases List.mem_append.mp hw with head | last
          · exact hb w head
          · rw [List.mem_singleton.mp last]; exact MaskExecution.runGate_bounded hb g)
        (by simp [hwidth, hfirst]; omega)
        (by simp only [List.length_append, List.length_nil, List.length_cons] at hq ⊢; omega)
    refine ⟨encoded :: tail, out :: rest, .cons hrel related, ?_, ?_, ?_, ?_, ?_⟩
    · rw [MonoReader.elim_cons_acc, listEq, hplain, List.append_assoc]
      rfl
    · simp [lengthEq]
    · exact ⟨hsorted.1, hsorted.2, by simpa using orderTail⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hvalid
      · exact validTail k hk
    · rw [MonoReader.elim_cons_acc]
      exact finalAlign

end PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

namespace PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

open PEqualNP.CircuitLowerBounds

private theorem sorted_value {small : MonotoneCheck.Gate} {large : Gate} {all : Nat}
    {bank : List Nat} (rel : sortedOf small large) (bounded : ∀ v ∈ bank, MaskExecution.bounded all v) :
    MaskExecution.runGate all bank large = small.run bank := by
  obtain ⟨op, order⟩ := rel
  cases h : small.op <;>
    simp only [h] at op <;>
    rcases order with direct | reversed
  · simpa [MonotoneCheck.Gate.run, MonotoneCheck.Op.run, h, op] using
      MaskExecution.pair_value direct bounded (Or.inl op)
  · simpa [MonotoneCheck.Gate.run, MonotoneCheck.Op.run, h, op, Nat.and_comm] using
      MaskExecution.pair_value reversed bounded (Or.inl op)
  · simpa [MonotoneCheck.Gate.run, MonotoneCheck.Op.run, h, op] using
      MaskExecution.pair_value direct bounded (Or.inr op)
  · simpa [MonotoneCheck.Gate.run, MonotoneCheck.Op.run, h, op, Nat.or_comm] using
      MaskExecution.pair_value reversed bounded (Or.inr op)

theorem sorted_trace {encoded : List MonotoneCheck.MarkedGate} {raw : List Gate} {all : Nat}
    (rel : List.Forall₂ (fun k g => sortedOf k.toGate g) encoded raw) :
    ∀ bank : List Nat, (∀ v ∈ bank, MaskExecution.bounded all v) →
      MaskExecution.wires all raw bank =
        encoded.foldl (fun bank g => bank ++ [g.toGate.run bank]) bank := by
  induction rel with
  | nil => intro bank _; rfl
  | @cons small large rest raw' next _ ih =>
    intro bank bounded
    have hword := sorted_value next bounded
    change MaskExecution.wires all raw' (bank ++ [MaskExecution.runGate all bank large]) =
      rest.foldl (fun bank g => bank ++ [g.toGate.run bank]) (bank ++ [small.toGate.run bank])
    rw [← hword]
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact bounded v hv
    · rw [List.mem_singleton.mp hv]
      exact MaskExecution.runGate_bounded bounded _

theorem orderedSpan_append (first second : List MonotoneCheck.MarkedGate) (width : Nat)
    (hfirst : orderedSpan first width) (hsecond : orderedSpan second (width + first.length)) :
    orderedSpan (first ++ second) width := by
  induction first generalizing width with
  | nil => simpa using hsecond
  | cons g gs ih =>
    obtain ⟨horder, hbound, htail⟩ := hfirst
    exact ⟨horder, hbound, ih (width+1) htail (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hsecond)⟩

theorem high_run_length (gates : List MonotoneCheck.MarkedGate) (bank : List Nat) :
    (MonotoneCheck.markedHighRun gates bank).length = bank.length + gates.length := by
  induction gates generalizing bank with
  | nil => simp [MonotoneCheck.markedHighRun]
  | cons g gs ih =>
    rw [MonotoneCheck.markedHighRun, ih]
    simp
    omega

theorem high_run_append (left right : List MonotoneCheck.MarkedGate) (bank : List Nat) :
    MonotoneCheck.markedHighRun (left ++ right) bank =
      MonotoneCheck.markedHighRun right (MonotoneCheck.markedHighRun left bank) := by
  induction left generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    exact ih (bank ++ [g.runHigh bank])

end PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Composition

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader

private theorem rawHigh_bounded : ∀ w ∈ rawHighInputs, MaskExecution.bounded 7 w := by
  have hb : rawHighInputs.all (fun w => (w &&& 7) == w) = true := by decide +kernel
  intro w hw row hrow
  have equal := Nat.beq_eq.mp (List.all_eq_true.mp hb w hw)
  have bit := congrArg (fun x : Nat => x.testBit row) equal
  simp only [Nat.testBit_and, hrow, Bool.and_false] at bit
  exact bit.symm

private theorem high_initial (q mark : Nat) (hq : 5 ≤ q) :
    HighAlignment q mark (start 4).1 rawHighInputs MonotoneCheck.highInputs := by
  refine ⟨by decide +kernel, ?_⟩
  intro i w hw
  have hlen : (start 4).1.length = 5 := by decide +kernel
  have hi : i < 5 := by
    by_contra outside
    rw [List.getD_eq_default _ _ (by omega)] at hw
    cases hw
  have hflag : (i == q) = false := Bool.eq_false_iff.mpr (fun h => by
    have he := Nat.beq_eq.mp h
    omega)
  have base : ∀ k : Fin 5, k.val < 4 →
      (start 4).1.getD k.val (Stat.const false) = Stat.wire k.val := by
    intro k
    fin_cases k <;> intro h <;> first | rfl | exact False.elim ((by decide : ¬ (4 : Nat) < 4) h)
  have branch : i < 4 := by
    by_contra hn
    have he : i = 4 := by omega
    rw [he] at hw
    have hf : (start 4).1.getD 4 (Stat.const false) = Stat.const false := rfl
    rw [hf] at hw
    cases hw
  have same : w = i := (Stat.wire.inj (hw.symm.trans (base ⟨i, hi⟩ branch)))
  subst w
  refine ⟨branch, fun e => False.elim (by omega), ?_⟩
  rw [MonotoneCheck.markedOperand, hflag]
  exact List.getD_append _ _ _ _ branch

private theorem raw_preserves {all : Nat} (gs : List Gate) (bank : List Nat) (i : Nat)
    (h : i < bank.length) : (MaskExecution.wires all gs bank).getD i 0 = bank.getD i 0 := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    change (MaskExecution.wires all gs (bank ++ [MaskExecution.runGate all bank g])).getD i 0 = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ h]

private theorem raw_wires_append (all : Nat) (first last : List Gate) (bank : List Nat) :
    MaskExecution.wires all (first ++ last) bank =
      MaskExecution.wires all last (MaskExecution.wires all first bank) := by
  simp [MaskExecution.wires, List.foldl_append]

private theorem true_or_word {q : Gate} {old : List Nat} {p : Nat}
    (hop : q.op = GateOp.or) (hp : q.inputs = [4, p] ∨ q.inputs = [p, 4])
    (hb : ∀ w ∈ old, MaskExecution.bounded 7 w) (fixed : old.getD 4 0 = 7) :
    MaskExecution.runGate 7 old q = 7 := by
  have hpBound := MaskExecution.getD_bounded hb p
  have orWord : (7 : Nat) ||| old.getD p 0 = 7 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases e : (7 : Nat).testBit i
    · simp only [e, Bool.false_or]
      exact hpBound i e
    · simp
  simp only [List.getD_eq_getElem?_getD] at fixed orWord
  rcases hp with left | right
  · simpa [hop, fixed, orWord] using MaskExecution.pair_value left hb (Or.inr hop)
  · simpa [hop, fixed, Nat.or_comm, orWord] using MaskExecution.pair_value right hb (Or.inr hop)

private theorem alignList_concat {A B : Type} {R : A → B → Prop}
    {a c : List A} {b d : List B} (pre : List.Forall₂ R a b) (post : List.Forall₂ R c d) :
    List.Forall₂ R (a ++ c) (b ++ d) := by
  induction pre with
  | nil => exact post
  | cons head rest ih => exact .cons head ih

theorem aligned_normalized_spans (pre : List Gate) (q : Gate) (post : List Gate)
    (mark p : Nat) (hop : q.op = GateOp.or) (hp : q.inputs = [4, p] ∨ q.inputs = [p, 4])
    (valid : ∀ g ∈ pre ++ q :: post, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hmark : mark < 4 + (elim 4 pre (start 4)).2.length)
    (readerState : (elim 4 (pre ++ q :: post) (start 4)).1.getD
      (5 + pre.length) (Stat.const false) = Stat.wire mark)
    (hq : NOk q) (reads : 4 ∈ q.inputs) (seven : (pre ++ q :: post).length = 7)
    (six : (elim 4 (pre ++ q :: post) (start 4)).2.length = 6) :
    ∃ marked : List MonotoneCheck.MarkedGate,
      List.Forall₂ (fun k g => sortedOf k.toGate g) marked (elim 4 (pre ++ q :: post) (start 4)).2 ∧
      marked.length = 6 ∧ orderedSpan marked 4 ∧ (∀ g ∈ marked, g.Valid mark) ∧
      HighAlignment (5 + pre.length) mark (elim 4 (pre ++ q :: post) (start 4)).1
        (MaskExecution.wires 7 (pre ++ q :: post) rawHighInputs)
        (MonotoneCheck.markedHighRun marked MonotoneCheck.highInputs) := by
  let before := elim 4 pre (start 4)
  let after := elimStep 4 before q
  have hsplit := seven_to_six_reader 4 pre q post hq reads seven six
  obtain ⟨hskip, hpre, hpost⟩ := hsplit
  obtain ⟨encodedPre, plainPre, preRep, preEq, preLen, preOrder, preValid, alignPre⟩ :=
    emit_marked_span 4 (5+pre.length) mark pre (start 4) rawHighInputs MonotoneCheck.highInputs
      (fun g hg => valid g (List.mem_append.mpr (Or.inl hg))) (by simpa [start] using hpre)
      (high_initial _ _ (by omega)) rawHigh_bounded (by decide +kernel) (Or.inl (by
        have hlen : rawHighInputs.length = 5 := by decide +kernel
        rw [hlen]))
  let old := MaskExecution.wires 7 pre rawHighInputs
  let bank := MonotoneCheck.markedHighRun encodedPre MonotoneCheck.highInputs
  have hbank_len : bank.length = 4 + before.2.length := by
    rw [high_run_length, preLen, hpre]
    rfl
  have hold_len : old.length = 5 + pre.length := by
    rw [← alignPre.length_eq, elim_stat_length]
    rfl
  have hold_bound : ∀ w ∈ old, MaskExecution.bounded 7 w :=
    MaskExecution.wire_bank_bounded pre rawHighInputs rawHigh_bounded
  have fixed : old.getD 4 0 = 7 := by
    rw [raw_preserves pre rawHighInputs 4 (by decide +kernel)]
    rfl
  have runQ := true_or_word hop hp hold_bound fixed
  have hstat : after.1 = before.1 ++ [Stat.wire mark] := by
    rw [reader_status] at readerState
    change after.1 = _
    change before.1 ++ [(simplify q.op (4 + before.2.length)
      (q.inputs.map fun i => before.1.getD i (Stat.const false))).2] = _
    rw [readerState]
  have alignAfter : HighAlignment (5 + pre.length) mark after.1 (old ++ [7]) bank := by
    rw [hstat]
    exact alignPre.append_reader hold_len (by rw [hbank_len]; exact hmark)
  obtain ⟨encodedPost, plainPost, postRep, postEq, postLen, postOrder, postValid, alignPost⟩ :=
    emit_marked_span 4 (5+pre.length) mark post after (old ++ [7]) bank
      (fun g hg => valid g (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hg))))
      hpost alignAfter (by
        intro w hw
        rcases List.mem_append.mp hw with oldMem | extra
        · exact hold_bound w oldMem
        · rw [List.mem_singleton.mp extra]; exact fun _ e => e)
      (by rw [hskip]; exact hbank_len) (Or.inr (by simp [hold_len]))
  refine ⟨encodedPre ++ encodedPost, ?_, ?_, ?_, ?_, ?_⟩
  · rw [elim_append_acc, elim_cons_acc, postEq, hskip, preEq]
    simpa [start] using alignList_concat preRep postRep
  · simp only [List.length_append, preLen, postLen]
    simp only [List.length_append, List.length_cons] at seven
    omega
  · apply orderedSpan_append _ _ 4 preOrder
    change orderedSpan encodedPost bank.length at postOrder
    rw [hbank_len] at postOrder
    change before.2.length = pre.length at hpre
    simpa only [preLen, hpre] using postOrder
  · intro g hg
    rcases List.mem_append.mp hg with left | right
    · exact preValid g left
    · exact postValid g right
  · rw [elim_append_acc, elim_cons_acc, raw_wires_append, high_run_append]
    change HighAlignment (5 + pre.length) mark (elim 4 post after).1
      (MaskExecution.wires 7 post (old ++ [MaskExecution.runGate 7 old q]))
      (MonotoneCheck.markedHighRun encodedPost bank)
    rw [runQ]
    exact alignPost

end PEqualNP.Outside.V_meta_71225__k9_aux.Composition

namespace PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader

open PEqualNP.MetaComplexity.Helpers PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

theorem reader_operand_false_of_cofactor_ne (n out p : ℕ) (pre : List Gate)
    (q : Gate) (post : List Gate) (y : Fin n → Bool)
    (hop : q.op = .or) (hargs : q.inputs = [n, p] ∨ q.inputs = [p, n])
    (hp : p ≠ n ∧ p < n + 1 + pre.length)
    (hpre : ∀ g ∈ pre, n ∉ g.inputs) (hpost : ∀ g ∈ post, n ∉ g.inputs)
    (hout : out ≠ n)
    (hdep : readerEval n (pre ++ q :: post) out false y ≠
      readerEval n (pre ++ q :: post) out true y) :
    (wiresFrom pre (List.ofFn y ++ [false])).getD p false = false := by
  let bank := fun b : Bool => wiresFrom pre (List.ofFn y ++ [b])
  have hlen (b : Bool) : (bank b).length = n + 1 + pre.length := by
    simp [bank, length_wiresFrom]
  have hfix (b : Bool) : (bank b).getD n false = b := readerEval_fixed n pre b y
  have hbank : ∀ j, j ≠ n → (bank false).getD j false = (bank true).getD j false := by
    refine wiresFrom_agree_on (fun j => j ≠ n) pre ?_
      (List.ofFn y ++ [false]) (List.ofFn y ++ [true]) (by simp) ?_
    · intro g hg j hj he
      exact hpre g hg (he ▸ hj)
    · intro j hj
      have hidx : j ≠ (List.ofFn y).length := by simpa using hj
      rw [getD_snoc_ne (List.ofFn y) false false j hidx,
          getD_snoc_ne (List.ofFn y) true false j hidx]
  change (bank false).getD p false = false
  cases hval : (bank false).getD p false with
  | false => rfl
  | true =>
    exfalso
    have hhigh : (bank true).getD p false = true := (hbank p hp.1).symm.trans hval
    have hq (b : Bool) : gateValue q (bank b) = true := by
      simp only [List.getD_eq_getElem?_getD] at hfix hval hhigh
      cases b <;> rcases hargs with ha | ha <;>
        simp [gateValue, hop, ha, GateOp.eval, hfix, hval, hhigh]
    have hnext : ∀ j, j ≠ n →
        (bank false ++ [gateValue q (bank false)]).getD j false =
          (bank true ++ [gateValue q (bank true)]).getD j false := by
      intro j hj
      by_cases hslot : j = n + 1 + pre.length
      · rw [getD_snoc_len (bank false) _ _ _ ((hlen false).trans hslot.symm),
            getD_snoc_len (bank true) _ _ _ ((hlen true).trans hslot.symm), hq false, hq true]
      · have hlo : j ≠ (bank false).length := fun e => hslot (e.trans (hlen false))
        have hhi : j ≠ (bank true).length := fun e => hslot (e.trans (hlen true))
        rw [getD_snoc_ne (bank false) _ _ _ hlo, getD_snoc_ne (bank true) _ _ _ hhi]
        exact hbank j hj
    apply hdep
    unfold readerEval
    rw [wiresFrom_append pre (q :: post) (List.ofFn y ++ [false]),
        wiresFrom_append pre (q :: post) (List.ofFn y ++ [true])]
    refine wiresFrom_agree_on (fun j => j ≠ n) post ?_
      (bank false ++ [gateValue q (bank false)])
      (bank true ++ [gateValue q (bank true)]) (by simp [hlen]) hnext out hout
    intro g hg j hj he
    exact hpost g hg (he ▸ hj)

end PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Composition

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction

private theorem cofactor_changes_on_samples : ∀ r : Fin 8, r.val ∈ [5, 6, 7] →
    swapped (Fin.snoc (sampleBits MonotoneCheck.lowRows r) false) ≠
      swapped (Fin.snoc (sampleBits MonotoneCheck.lowRows r) true) := by decide +kernel

private theorem specific_dependence : ∃ y : Fin 4 → Bool, swapped (Fin.snoc y false) ≠ swapped (Fin.snoc y true) :=
  ⟨fun i => (4 : Nat).testBit i.val, by decide +kernel⟩

private theorem bit_mark_eligible (w : Nat)
    (hz : ∀ i : Fin 8, i.val ∈ [5, 6, 7] → w.testBit i.val = false) :
    MonotoneCheck.eligibleMark w = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hs : i < 8
  · have h : ∀ j : Fin 8, (224 : Nat).testBit j.val = true → j.val ∈ [5, 6, 7] := by decide +kernel
    by_cases hb : (224 : Nat).testBit i = true
    · rw [hz ⟨i, hs⟩ (h ⟨i, hs⟩ hb), Bool.false_and]
    · simp [Bool.eq_false_iff.mpr hb]
  · have hi : (255 : Nat).testBit i = false := by
      change (2 ^ 8 - 1 : Nat).testBit i = false
      rw [Nat.testBit_two_pow_sub_one]
      simp [hs]
    have hmask : (224 : Nat) &&& 255 = 224 := by decide
    have hb := congrArg (fun v : Nat => v.testBit i) hmask
    simp only [Nat.testBit_and, hi, Bool.and_false] at hb
    rw [← hb, Bool.and_false]

private theorem all_low_bounded : ∀ w ∈ MonotoneCheck.lowInputs, MaskExecution.bounded 255 w := by
  have hb : MonotoneCheck.lowInputs.all (fun w => (w &&& 255) == w) = true := by decide +kernel
  intro w hw row hrow
  have equal := Nat.beq_eq.mp (List.all_eq_true.mp hb w hw)
  have bit := congrArg (fun x : Nat => x.testBit row) equal
  simp only [Nat.testBit_and, hrow, Bool.and_false] at bit
  exact bit.symm

private theorem elim_keeps_prefix (n : Nat) (gates : List Gate) (acc : MonoReader.Acc) :
    ∃ rest, (elim n gates acc).2 = acc.2 ++ rest := by
  induction gates generalizing acc with
  | nil => exact ⟨[], by simp [elim]⟩
  | cons g gs ih =>
    obtain ⟨tail, ht⟩ := ih (elimStep n acc g)
    exact ⟨(simplify g.op (n+acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList ++ tail,
      by simpa only [elim_cons_acc, elimStep, List.append_assoc] using ht⟩

private theorem sorted_monotone {encoded : List MonotoneCheck.MarkedGate} {raw : List Gate}
    (rel : List.Forall₂ (fun e g => sortedOf e.toGate g) encoded raw) :
    ∀ g ∈ raw, g.op = GateOp.and ∨ g.op = GateOp.or := by
  induction rel with
  | nil => intro g hg; simp at hg
  | @cons e head es tail hr _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases he : e.toGate.op <;> simp only [sortedOf, he] at hr
      · exact Or.inl hr.1
      · exact Or.inr hr.1
    · exact ih g hg

private theorem ordered_gates (marked : List MonotoneCheck.MarkedGate) (width : Nat)
    (ho : orderedSpan marked width) :
    PEqualNP.Outside.V_meta_71225__k9_aux.Reflect.orderedTrace
      (marked.map MonotoneCheck.MarkedGate.toGate) width := by
  induction marked generalizing width with
  | nil => trivial
  | cons g gs ih => exact ⟨ho.1, ho.2.1, ih _ ho.2.2⟩

private theorem last_is_word {values : List Nat} {word : Nat}
    (hlen : values.length = 10) (hget : values.getD 9 0 = word) : values.getLast? = some word := by
  have nine : 9 < values.length := by omega
  rw [List.getD_eq_getElem _ _ nine] at hget
  rw [List.getLast?_eq_getElem?, hlen]
  simpa only [show 10 - 1 = 9 by decide, List.getElem?_eq_getElem nine, hget]

private theorem low_eligible (pre : List Gate) (q : Gate) (post : List Gate) (C : Circuit)
    (mark p : Nat) (hgates : C.gates = pre ++ q :: post)
    (refined : ∀ b y, readerEval 4 (pre ++ q :: post) C.output b y = !(swapped (Fin.snoc y b)))
    (qop : q.op = GateOp.or) (qparams : q.inputs = [4, p] ∨ q.inputs = [p, 4])
    (pne : p ≠ 4) (pbound : p < (elim 4 pre (start 4)).1.length)
    (aliasStatus : (elim 4 pre (start 4)).1.getD p (Stat.const false) = Stat.wire mark)
    (small : mark < 4 + (elim 4 pre (start 4)).2.length)
    (hpre : ∀ g ∈ pre, 4 ∉ g.inputs) (hpost : ∀ g ∈ post, 4 ∉ g.inputs)
    (ok : ∀ g ∈ pre, NOk g) (hout : C.output ≠ 4)
    {rest : List Gate} (hmono : ∀ g ∈ (elim 4 pre (start 4)).2 ++ rest, g.op = GateOp.and ∨ g.op = GateOp.or) :
    MonotoneCheck.eligibleMark
      ((MaskExecution.wires 255 ((elim 4 pre (start 4)).2 ++ rest) MonotoneCheck.lowInputs).getD mark 0) = true := by
  apply bit_mark_eligible
  intro r hr
  let before := elim 4 pre (start 4)
  let y := sampleBits MonotoneCheck.lowRows r
  obtain ⟨active, init, _⟩ := low_input_rows r
  have hd : readerEval 4 (pre ++ q :: post) C.output false y ≠
      readerEval 4 (pre ++ q :: post) C.output true y := by
    rw [refined, refined]
    exact fun e => cofactor_changes_on_samples r hr (Bool.not_inj e)
  have hb : p < 5 + pre.length := by
    rw [elim_stat_length] at pbound
    change p < 5 + pre.length at pbound
    exact pbound
  have rawFalse := reader_operand_false_of_cofactor_ne 4 C.output p pre q post y
    qop qparams ⟨pne, hb⟩ hpre hpost hout hd
  have inv := inv_elim 4 (List.ofFn y) (by simp) pre (List.ofFn y ++ [false])
    (start 4) (fun g hg => (ok g hg).1) (inv_init 4 false y)
  have halign := (inv.2 p).2
  rw [aliasStatus, Stat.val, rawFalse] at halign
  have beforeMono : ∀ g ∈ before.2, g.op = GateOp.and ∨ g.op = GateOp.or :=
    fun g hg => hmono g (List.mem_append.mpr (Or.inl hg))
  have hpersist : mark < (MaskExecution.wires 255 before.2 MonotoneCheck.lowInputs).length := by
    unfold MaskExecution.wires
    have hl : ∀ (gs : List Gate) (words : List Nat),
        (gs.foldl (fun old g => old ++ [MaskExecution.runGate 255 old g]) words).length =
          words.length + gs.length := by
      intro gs
      induction gs with
      | nil => intro bank; simp
      | cons g gs ih => intro bank; simp [ih]; omega
    rw [hl]
    exact small
  change ((MaskExecution.wires 255 (before.2 ++ rest) MonotoneCheck.lowInputs).getD mark 0).testBit r.val = false
  rw [raw_wires_append, raw_preserves _ _ _ hpersist]
  exact (MaskExecution.output_bits active ⟨before.2, mark⟩ beforeMono MonotoneCheck.lowInputs).trans
    (by rw [init]; exact halign)

end PEqualNP.Outside.V_meta_71225__k9_aux.Composition

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Composition

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Outside.V_meta_71225__k9_aux.MonoReader PEqualNP.Outside.V_meta_71225__k9_aux.ChargedRestriction
open PEqualNP.Outside.V_meta_71225__k9_aux.Reflect

theorem no_short_monotone
    (signed : ¬ Signed.Reaches 5 Signed.target)
    (blocks : ∀ rep ∈ orbitReps, ∀ k ≤ 4, search 255 true 23 k (rep :: frontierInputs) = false)
    (searchNo : MonotoneCheck.check = false) : MonotoneImpossible := by
  intro C hsize hmono heval
  let R := Relabel.relabel 5 5 rotate C
  have rmono : ∀ g ∈ R.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hg
    simpa [Relabel.relGate] using hmono orig horig
  have rsize : R.size ≤ 7 := by simpa [R, Relabel.relabel, Circuit.size] using hsize
  have rvalid : ∀ g ∈ R.gates, NOk g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := rmono g hg
    rcases hop with ha | ho
    · simp [NOk, Ok, ha, hlen]
    · simp [NOk, Ok, ho, hlen]
  have rval : ∀ x : Fin 5 → Bool, R.eval (List.ofFn x) = !(swapped x) := by
    intro x
    rw [relabelEval]
    exact heval (x ∘ rotate)
  obtain ⟨seven, six, ⟨q, mq, hread⟩, out, hstatus, lowEval⟩ :=
    tight_monotone_low signed R rsize rvalid rval
  obtain ⟨pre, post, rgates⟩ := List.append_of_mem mq
  let all := pre ++ q :: post
  let final := elim 4 all (start 4)
  have listEq : R.gates = all := rgates
  have seven' : all.length = 7 := by rwa [← listEq]
  have six' : final.2.length = 6 := by simpa only [final, ← listEq] using six
  have evalReader : ∀ b y, readerEval 4 all R.output b y = !(swapped (Fin.snoc y b)) := by
    intro b y
    rw [← listEq, readerEval_eq_snoc]
    exact rval (Fin.snoc y b)
  have lowNonconst : ∃ y z, readerEval 4 all R.output false y ≠ readerEval 4 all R.output false z := by
    obtain ⟨y, z, he⟩ := nonconstant_again R rval false
    exact ⟨y, z, by rw [evalReader, evalReader]; simpa only [rval] using he⟩
  have highNonconst : ∃ y z, readerEval 4 all R.output true y ≠ readerEval 4 all R.output true z := by
    obtain ⟨y, z, he⟩ := nonconstant_again R rval true
    exact ⟨y, z, by rw [evalReader, evalReader]; simpa only [rval] using he⟩
  have dep : ∃ y, readerEval 4 all R.output false y ≠ readerEval 4 all R.output true y := by
    obtain ⟨y, hy⟩ := specific_dependence
    exact ⟨y, by rw [evalReader, evalReader]; exact fun e => hy (Bool.not_inj e)⟩
  have outputNe : R.output ≠ 4 := by
    intro e
    obtain ⟨x, y, hne⟩ := lowNonconst
    exact hne (by rw [e, readerEval_fixed, readerEval_fixed])
  have valid : ∀ g ∈ all, NOk g := by simpa only [← listEq] using rvalid
  have mono : ∀ g ∈ all, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    simpa only [← listEq] using rmono
  have hq : q ∈ all := List.mem_append.mpr (Or.inr List.mem_cons_self)
  obtain ⟨mark, markStatus⟩ := seven_to_six_reader_wire 4 R.output pre q post valid hread
    seven' six' lowNonconst dep
  have preValid : ∀ g ∈ pre, NOk g := by
    intro g hg
    exact valid g (List.mem_append.mpr (Or.inl hg))
  obtain ⟨qOr, p, qPair, pAlias, pNe, pBound, markBound⟩ := final_reader_wire_alias 4 mark pre q post
    (fun g hg => (preValid g hg).1) (mono q hq).1 (mono q hq).2 hread markStatus
  have outputNotReader := reader_wire_ne_output 4 R.output mark pre q post
    (fun g hg => (preValid g hg).1) (mono q hq).1 (mono q hq).2 hread markStatus highNonconst
  obtain ⟨preNoRead, postNoRead⟩ := seven_to_six_no_other_reads 4 pre q post valid hread seven' six'
  obtain ⟨marked, sorted, length, order, mvalid, aligned⟩ := aligned_normalized_spans pre q post mark p
    qOr qPair mono markBound markStatus (valid q hq) hread seven' six'
  let gates := marked.map MonotoneCheck.MarkedGate.toGate
  have lens : gates.length = 6 := by simp [gates, length]
  have horder := ordered_gates marked 4 order
  have hsortedTrace : MaskExecution.wires 255 final.2 MonotoneCheck.lowInputs = MonotoneCheck.lowTrace gates := by
    simpa only [gates, MonotoneCheck.lowTrace, List.foldl_map] using
      sorted_trace sorted MonotoneCheck.lowInputs all_low_bounded
  have lowOut : (MonotoneCheck.lowTrace gates).getD out 0 = MonotoneCheck.lowTarget := by
    rw [← hsortedTrace]
    exact low_word ⟨final.2, out⟩ (sorted_monotone sorted)
      (by simpa only [final, ← listEq] using lowEval)
  let high := MonotoneCheck.markedHighRun marked MonotoneCheck.highInputs
  have highLen : high.length = 10 := by
    rw [high_run_length, length]
    decide +kernel
  have outStatus : final.1.getD R.output (Stat.const false) = Stat.wire out := by
    simpa only [final, ← listEq] using hstatus
  obtain ⟨outBound, _, outWord⟩ := aligned.lookup R.output out outStatus
  have outLt : out < 10 := by simpa only [← highLen] using outBound
  have last : out = 9 := low_output_is_last blocks gates lens out outLt lowOut
  have loWord : (MonotoneCheck.lowTrace gates).getD 9 0 = MonotoneCheck.lowTarget := last ▸ lowOut
  have lowLen : (MonotoneCheck.lowTrace gates).length = 10 := by
    change (valuesAfter gates MonotoneCheck.lowInputs).length = 10
    rw [values_push_length, lens]
    decide +kernel
  have hmem : 15 ∈ MonotoneCheck.lowTrace gates := by
    have h9 : 9 < (MonotoneCheck.lowTrace gates).length := by omega
    rw [List.getD_eq_getElem _ _ h9] at loWord
    change MonotoneCheck.lowTarget ∈ MonotoneCheck.lowTrace gates
    rw [← loWord]
    exact List.getElem_mem h9
  have fresh := six_low_gates_are_fresh blocks gates lens horder hmem
  have usesFifth := low_last_uses_fifth blocks gates lens horder loWord
  have flag : (R.output == 5 + pre.length) = false := Bool.eq_false_iff.mpr (fun e =>
    outputNotReader (Nat.beq_eq.mp e))
  have hwanted : (MaskExecution.wires 7 all rawHighInputs).getD R.output 0 = MonotoneCheck.highTarget := by
    simpa only [← listEq] using high_word R (fun g hg => (rmono g hg).1) rval
  have highOut : high.getD 9 0 = MonotoneCheck.highTarget := by
    rw [hwanted, last, MonotoneCheck.markedOperand, flag] at outWord
    simpa only [high, Bool.false_eq_true, ite_false] using outWord.symm
  have highHit := MonotoneCheck.highHit_of_markedHighInputs mvalid (last_is_word highLen highOut)
  obtain ⟨skip, preLen, _⟩ := seven_to_six_reader 4 pre q post (valid q hq) hread seven' six'
  obtain ⟨rest, hkeep⟩ := elim_keeps_prefix 4 post (elimStep 4 (elim 4 pre (start 4)) q)
  have finalCode : final.2 = (elim 4 pre (start 4)).2 ++ rest := by
    change (elim 4 (pre ++ q :: post) (start 4)).2 = _
    rw [elim_append_acc, elim_cons_acc, hkeep, skip]
  have heligible : MonotoneCheck.eligibleMark ((MonotoneCheck.lowTrace gates).getD mark 0) = true := by
    rw [← hsortedTrace, finalCode]
    apply low_eligible pre q post R mark p rgates evalReader qOr qPair pNe pBound pAlias markBound
      preNoRead postNoRead preValid outputNe
    rw [← finalCode]
    exact sorted_monotone sorted
  have markLo : 4 ≤ mark := by
    by_contra hsmall
    have hidx : mark < MonotoneCheck.lowInputs.length := by change mark < 4; omega
    rw [← hsortedTrace, raw_preserves _ _ _ hidx] at heligible
    have disallowed : ∀ i : Fin 4,
        MonotoneCheck.eligibleMark (MonotoneCheck.lowInputs.getD i.val 0) = false := by decide +kernel
    exact Bool.false_ne_true ((disallowed ⟨mark, hidx⟩).symm.trans heligible)
  have late : post ≠ [] := by
    intro empty
    subst post
    obtain ⟨y, neq⟩ := dep
    exact neq (readerEval_agree_off 4 R.output pre q [] preNoRead (by simp) outputNe outputNotReader y)
  have markHi : mark < 9 := by
    rw [preLen] at markBound
    have hpost : 0 < post.length := List.length_pos_iff.mpr late
    change (pre ++ q :: post).length = 7 at seven'
    simp only [List.length_append, List.length_cons] at seven'
    omega
  have packed : MonotoneCheck.PackedCounterexample gates mark :=
    ⟨lens, fresh, usesFifth, last_is_word lowLen loWord, markLo, markHi, heligible, highHit⟩
  exact Bool.false_ne_true (searchNo.symm.trans (MonotoneCheck.packedCounterexample_implies_check packed))

end PEqualNP.Outside.V_meta_71225__k9_aux.Composition

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Composition

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_71225__k9_aux.Reflect

private theorem signed_available {bank : List Nat} {w : Nat} (h : Signed.Avail bank w) :
    w ∈ signedInputs 65535 bank := by
  simp only [Signed.Avail, Signed.full] at h
  simp only [signedInputs, unsignedInputs, List.mem_eraseDups, List.mem_append,
    List.mem_cons, List.mem_map]
  rcases h with rfl | rfl | ⟨v, hv, hh | hh⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inr (Or.inr (hh.symm ▸ hv)))
  · exact Or.inr ⟨v, hv, by simpa [neg, Signed.compl, Signed.full, Nat.xor_comm] using hh.symm⟩

private theorem signed_steps {n : Nat} {bank : List Nat} (h : Signed.Reach n bank) :
    Built 65535 fullInputs n bank := by
  induction h with
  | start => exact .start
  | stepAnd _ ha hb ih => exact .add ih (signed_available ha) (signed_available hb)

private theorem noSigned (blocked : ∀ {n : Nat} {bank : List Nat}, n ≤ 5 →
    Built 65535 fullInputs n bank → 383 ∈ signedInputs 65535 bank → False) :
    ¬ Signed.Reaches 5 Signed.target := by
  rintro ⟨n, bank, hn, trail, value⟩
  exact blocked hn (signed_steps trail) (signed_available value)

private def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 6]⟩,
    ⟨.or, [0, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 3]⟩,
    ⟨.and, [4, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem upper : HasCircuitSize 5 target5 9 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩

theorem lower
    (blocked : ∀ {n : Nat} {bank : List Nat}, n ≤ 5 → Built 65535 fullInputs n bank →
      383 ∈ signedInputs 65535 bank → False)
    (block : ∀ rep ∈ orbitReps, ∀ k ≤ 4, search 255 true 23 k (rep :: frontierInputs) = false)
    (mono : MonotoneCheck.check = false) : ∀ t, HasCircuitSize 5 target5 t → 9 ≤ t := by
  intro t h
  by_contra little
  have hsigned := noSigned blocked
  have hmono := no_short_monotone hsigned block mono
  apply noEight hmono hsigned
  obtain ⟨C, ok, size, eval⟩ := h
  exact ⟨C, ok, by omega, eval⟩

end PEqualNP.Outside.V_meta_71225__k9_aux.Composition

namespace PEqualNP.Outside.V_meta_71225__k9_aux.Reflect

section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_9 : search 255 true 23 3 (9 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_10 : search 255 true 23 3 (10 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_32 : search 255 true 23 3 (32 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_34 : search 255 true 23 3 (34 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_33 : search 255 true 23 3 (33 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_11 : search 255 true 23 3 (11 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_12 : search 255 true 23 3 (12 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_64 : search 255 true 23 3 (64 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_73 : search 255 true 23 3 (73 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_68 : search 255 true 23 3 (68 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_65 : search 255 true 23 3 (65 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_13 : search 255 true 23 3 (13 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_127 : search 255 true 23 3 (127 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_117 : search 255 true 23 3 (117 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_123 : search 255 true 23 3 (123 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_125 : search 255 true 23 3 (125 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_14 : search 255 true 23 3 (14 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_47 : search 255 true 23 3 (47 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_79 : search 255 true 23 3 (79 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_112 : search 255 true 23 3 (112 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_111 : search 255 true 23 3 (111 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_80 : search 255 true 23 3 (80 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_48 : search 255 true 23 3 (48 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_2 : search 255 true 23 3 (2 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter4_1 : search 255 true 23 3 (1 :: 4 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactNext4 : moves 255 true (4 :: frontierInputs) = [9, 10, 32, 34, 33, 11, 12, 64, 73, 68, 65, 13, 127, 117, 123, 125, 14, 47, 79, 112, 111, 80, 48, 2, 1] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noFinish4 : finishTwo 255 true (4 :: frontierInputs) 23 = false :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noRep4 (k : Nat) (hk : k ≤ 4) :
    search 255 true 23 k (4 :: frontierInputs) = false := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (finishTwo 255 true (4 :: frontierInputs) 23 ||
      (moves 255 true (4 :: frontierInputs)).any
        (fun w => search 255 true 23 3 (w :: 4 :: frontierInputs))) = false
    simp only [noFinish4, exactNext4, List.any_cons, List.any_nil, Bool.false_or,
      noAfter4_9, noAfter4_10, noAfter4_32, noAfter4_34, noAfter4_33, noAfter4_11, noAfter4_12, noAfter4_64, noAfter4_73, noAfter4_68, noAfter4_65, noAfter4_13, noAfter4_127, noAfter4_117, noAfter4_123, noAfter4_125, noAfter4_14, noAfter4_47, noAfter4_79, noAfter4_112, noAfter4_111, noAfter4_80, noAfter4_48, noAfter4_2, noAfter4_1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_8 : search 255 true 23 3 (8 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_1 : search 255 true 23 3 (1 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_10 : search 255 true 23 3 (10 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_32 : search 255 true 23 3 (32 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_34 : search 255 true 23 3 (34 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_33 : search 255 true 23 3 (33 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_11 : search 255 true 23 3 (11 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_12 : search 255 true 23 3 (12 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_64 : search 255 true 23 3 (64 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_68 : search 255 true 23 3 (68 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_65 : search 255 true 23 3 (65 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_13 : search 255 true 23 3 (13 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_127 : search 255 true 23 3 (127 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_121 : search 255 true 23 3 (121 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_123 : search 255 true 23 3 (123 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_125 : search 255 true 23 3 (125 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_14 : search 255 true 23 3 (14 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_47 : search 255 true 23 3 (47 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_79 : search 255 true 23 3 (79 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_112 : search 255 true 23 3 (112 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_6 : search 255 true 23 3 (6 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_111 : search 255 true 23 3 (111 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_80 : search 255 true 23 3 (80 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_4 : search 255 true 23 3 (4 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_48 : search 255 true 23 3 (48 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter9_2 : search 255 true 23 3 (2 :: 9 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactNext9 : moves 255 true (9 :: frontierInputs) = [8, 1, 10, 32, 34, 33, 11, 12, 64, 68, 65, 13, 127, 121, 123, 125, 14, 47, 79, 112, 6, 111, 80, 4, 48, 2] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noFinish9 : finishTwo 255 true (9 :: frontierInputs) 23 = false :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noRep9 (k : Nat) (hk : k ≤ 4) :
    search 255 true 23 k (9 :: frontierInputs) = false := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (finishTwo 255 true (9 :: frontierInputs) 23 ||
      (moves 255 true (9 :: frontierInputs)).any
        (fun w => search 255 true 23 3 (w :: 9 :: frontierInputs))) = false
    simp only [noFinish9, exactNext9, List.any_cons, List.any_nil, Bool.false_or,
      noAfter9_8, noAfter9_1, noAfter9_10, noAfter9_32, noAfter9_34, noAfter9_33, noAfter9_11, noAfter9_12, noAfter9_64, noAfter9_68, noAfter9_65, noAfter9_13, noAfter9_127, noAfter9_121, noAfter9_123, noAfter9_125, noAfter9_14, noAfter9_47, noAfter9_79, noAfter9_112, noAfter9_6, noAfter9_111, noAfter9_80, noAfter9_4, noAfter9_48, noAfter9_2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_9 : search 255 true 23 3 (9 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_10 : search 255 true 23 3 (10 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_2 : search 255 true 23 3 (2 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_1 : search 255 true 23 3 (1 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_32 : search 255 true 23 3 (32 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_34 : search 255 true 23 3 (34 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_33 : search 255 true 23 3 (33 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_12 : search 255 true 23 3 (12 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_64 : search 255 true 23 3 (64 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_68 : search 255 true 23 3 (68 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_65 : search 255 true 23 3 (65 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_13 : search 255 true 23 3 (13 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_127 : search 255 true 23 3 (127 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_123 : search 255 true 23 3 (123 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_125 : search 255 true 23 3 (125 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_14 : search 255 true 23 3 (14 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_47 : search 255 true 23 3 (47 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_79 : search 255 true 23 3 (79 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_112 : search 255 true 23 3 (112 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_4 : search 255 true 23 3 (4 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_111 : search 255 true 23 3 (111 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_80 : search 255 true 23 3 (80 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter11_48 : search 255 true 23 3 (48 :: 11 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactNext11 : moves 255 true (11 :: frontierInputs) = [9, 10, 2, 1, 32, 34, 33, 12, 64, 68, 65, 13, 127, 123, 125, 14, 47, 79, 112, 4, 111, 80, 48] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noFinish11 : finishTwo 255 true (11 :: frontierInputs) 23 = false :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noRep11 (k : Nat) (hk : k ≤ 4) :
    search 255 true 23 k (11 :: frontierInputs) = false := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (finishTwo 255 true (11 :: frontierInputs) 23 ||
      (moves 255 true (11 :: frontierInputs)).any
        (fun w => search 255 true 23 3 (w :: 11 :: frontierInputs))) = false
    simp only [noFinish11, exactNext11, List.any_cons, List.any_nil, Bool.false_or,
      noAfter11_9, noAfter11_10, noAfter11_2, noAfter11_1, noAfter11_32, noAfter11_34, noAfter11_33, noAfter11_12, noAfter11_64, noAfter11_68, noAfter11_65, noAfter11_13, noAfter11_127, noAfter11_123, noAfter11_125, noAfter11_14, noAfter11_47, noAfter11_79, noAfter11_112, noAfter11_4, noAfter11_111, noAfter11_80, noAfter11_48]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_4 : search 255 true 23 3 (4 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_64 : search 255 true 23 3 (64 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_9 : search 255 true 23 3 (9 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_10 : search 255 true 23 3 (10 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_32 : search 255 true 23 3 (32 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_34 : search 255 true 23 3 (34 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_33 : search 255 true 23 3 (33 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_11 : search 255 true 23 3 (11 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_12 : search 255 true 23 3 (12 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_65 : search 255 true 23 3 (65 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_13 : search 255 true 23 3 (13 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_127 : search 255 true 23 3 (127 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_117 : search 255 true 23 3 (117 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_123 : search 255 true 23 3 (123 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_125 : search 255 true 23 3 (125 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_14 : search 255 true 23 3 (14 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_79 : search 255 true 23 3 (79 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_47 : search 255 true 23 3 (47 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_112 : search 255 true 23 3 (112 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_111 : search 255 true 23 3 (111 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_49 : search 255 true 23 3 (49 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_80 : search 255 true 23 3 (80 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_48 : search 255 true 23 3 (48 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_2 : search 255 true 23 3 (2 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noAfter68_1 : search 255 true 23 3 (1 :: 68 :: frontierInputs) = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactNext68 : moves 255 true (68 :: frontierInputs) = [4, 64, 9, 10, 32, 34, 33, 11, 12, 65, 13, 127, 117, 123, 125, 14, 79, 47, 112, 111, 49, 80, 48, 2, 1] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noFinish68 : finishTwo 255 true (68 :: frontierInputs) 23 = false :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noRep68 (k : Nat) (hk : k ≤ 4) :
    search 255 true 23 k (68 :: frontierInputs) = false := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (finishTwo 255 true (68 :: frontierInputs) 23 ||
      (moves 255 true (68 :: frontierInputs)).any
        (fun w => search 255 true 23 3 (w :: 68 :: frontierInputs))) = false
    simp only [noFinish68, exactNext68, List.any_cons, List.any_nil, Bool.false_or,
      noAfter68_4, noAfter68_64, noAfter68_9, noAfter68_10, noAfter68_32, noAfter68_34, noAfter68_33, noAfter68_11, noAfter68_12, noAfter68_65, noAfter68_13, noAfter68_127, noAfter68_117, noAfter68_123, noAfter68_125, noAfter68_14, noAfter68_79, noAfter68_47, noAfter68_112, noAfter68_111, noAfter68_49, noAfter68_80, noAfter68_48, noAfter68_2, noAfter68_1]

end

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coverReps : ∀ rep ∈ orbitReps, ∀ k ≤ 4,
    search 255 true 23 k (rep :: frontierInputs) = false := by
  intro rep h k hk
  simp only [orbitReps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact noRep4 k hk
  · exact noRep9 k hk
  · exact noRep11 k hk
  · exact noRep68 k hk

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem noSignedFive {n : Nat} {bank : List Nat} (hn : n ≤ 5)
    (built : Built 65535 fullInputs n bank) (goalIn : 383 ∈ signedInputs 65535 bank) : False := by
  have projected := built.pack signedRows
  have goalProjected := pack_avail (marks := signedRows) goalIn
  simp only [packedEndpoints.1, packedEndpoints.2.1, packedEndpoints.2.2] at projected goalProjected
  exact no_five_using_reps coverReps hn projected goalProjected
end PEqualNP.Outside.V_meta_71225__k9_aux.Reflect

namespace PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck

section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_17 :
    (shardArms 2 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_119 :
    (shardArms 2 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_33 :
    (shardArms 2 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_123 :
    (shardArms 2 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_191 :
    (shardArms 2 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_65 :
    (shardArms 2 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_125 :
    (shardArms 2 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_4 :
    (shardArms 2 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_223 :
    (shardArms 2 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_0 :
    (shardArms 2 0).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_87 :
    (shardArms 2 87).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_8 :
    (shardArms 2 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_239 :
    (shardArms 2 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard2_107 :
    (shardArms 2 107).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond2 : fresh (lowInputs ++ [2]) = [17, 119, 33, 123, 191, 65, 125, 4, 223, 0, 87, 8, 239, 107] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch2 : (branchArms 2).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond2, List.any_cons, List.any_nil, Bool.false_or,
    noShard2_17, noShard2_119, noShard2_33, noShard2_123, noShard2_191, noShard2_65, noShard2_125, noShard2_4, noShard2_223, noShard2_0, noShard2_87, noShard2_8, noShard2_239, noShard2_107]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_17 :
    (shardArms 4 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_119 :
    (shardArms 4 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_33 :
    (shardArms 4 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_123 :
    (shardArms 4 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_2 :
    (shardArms 4 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_191 :
    (shardArms 4 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_0 :
    (shardArms 4 0).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_55 :
    (shardArms 4 55).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_65 :
    (shardArms 4 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_125 :
    (shardArms 4 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_223 :
    (shardArms 4 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_8 :
    (shardArms 4 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_239 :
    (shardArms 4 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard4_109 :
    (shardArms 4 109).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond4 : fresh (lowInputs ++ [4]) = [17, 119, 33, 123, 2, 191, 0, 55, 65, 125, 223, 8, 239, 109] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch4 : (branchArms 4).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond4, List.any_cons, List.any_nil, Bool.false_or,
    noShard4_17, noShard4_119, noShard4_33, noShard4_123, noShard4_2, noShard4_191, noShard4_0, noShard4_55, noShard4_65, noShard4_125, noShard4_223, noShard4_8, noShard4_239, noShard4_109]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_17 :
    (shardArms 8 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_119 :
    (shardArms 8 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_33 :
    (shardArms 8 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_123 :
    (shardArms 8 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_2 :
    (shardArms 8 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_191 :
    (shardArms 8 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_0 :
    (shardArms 8 0).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_59 :
    (shardArms 8 59).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_65 :
    (shardArms 8 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_125 :
    (shardArms 8 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_4 :
    (shardArms 8 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_223 :
    (shardArms 8 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_93 :
    (shardArms 8 93).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard8_239 :
    (shardArms 8 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond8 : fresh (lowInputs ++ [8]) = [17, 119, 33, 123, 2, 191, 0, 59, 65, 125, 4, 223, 93, 239] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch8 : (branchArms 8).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond8, List.any_cons, List.any_nil, Bool.false_or,
    noShard8_17, noShard8_119, noShard8_33, noShard8_123, noShard8_2, noShard8_191, noShard8_0, noShard8_59, noShard8_65, noShard8_125, noShard8_4, noShard8_223, noShard8_93, noShard8_239]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_119 :
    (shardArms 17 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_33 :
    (shardArms 17 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_123 :
    (shardArms 17 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_2 :
    (shardArms 17 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_191 :
    (shardArms 17 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_65 :
    (shardArms 17 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_125 :
    (shardArms 17 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_4 :
    (shardArms 17 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_223 :
    (shardArms 17 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_8 :
    (shardArms 17 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_239 :
    (shardArms 17 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_1 :
    (shardArms 17 1).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_121 :
    (shardArms 17 121).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_0 :
    (shardArms 17 0).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard17_159 :
    (shardArms 17 159).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond17 : fresh (lowInputs ++ [17]) = [119, 33, 123, 2, 191, 65, 125, 4, 223, 8, 239, 1, 121, 0, 159] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch17 : (branchArms 17).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond17, List.any_cons, List.any_nil, Bool.false_or,
    noShard17_119, noShard17_33, noShard17_123, noShard17_2, noShard17_191, noShard17_65, noShard17_125, noShard17_4, noShard17_223, noShard17_8, noShard17_239, noShard17_1, noShard17_121, noShard17_0, noShard17_159]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_17 :
    (shardArms 33 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_119 :
    (shardArms 33 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_123 :
    (shardArms 33 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_2 :
    (shardArms 33 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_191 :
    (shardArms 33 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_65 :
    (shardArms 33 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_125 :
    (shardArms 33 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_4 :
    (shardArms 33 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_223 :
    (shardArms 33 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_1 :
    (shardArms 33 1).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_117 :
    (shardArms 33 117).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_8 :
    (shardArms 33 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_239 :
    (shardArms 33 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_0 :
    (shardArms 33 0).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard33_175 :
    (shardArms 33 175).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond33 : fresh (lowInputs ++ [33]) = [17, 119, 123, 2, 191, 65, 125, 4, 223, 1, 117, 8, 239, 0, 175] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch33 : (branchArms 33).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond33, List.any_cons, List.any_nil, Bool.false_or,
    noShard33_17, noShard33_119, noShard33_123, noShard33_2, noShard33_191, noShard33_65, noShard33_125, noShard33_4, noShard33_223, noShard33_1, noShard33_117, noShard33_8, noShard33_239, noShard33_0, noShard33_175]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_17 :
    (shardArms 65 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_119 :
    (shardArms 65 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_33 :
    (shardArms 65 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_123 :
    (shardArms 65 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_2 :
    (shardArms 65 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_191 :
    (shardArms 65 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_1 :
    (shardArms 65 1).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_115 :
    (shardArms 65 115).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_125 :
    (shardArms 65 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_4 :
    (shardArms 65 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_223 :
    (shardArms 65 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_8 :
    (shardArms 65 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_239 :
    (shardArms 65 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_0 :
    (shardArms 65 0).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard65_207 :
    (shardArms 65 207).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond65 : fresh (lowInputs ++ [65]) = [17, 119, 33, 123, 2, 191, 1, 115, 125, 4, 223, 8, 239, 0, 207] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch65 : (branchArms 65).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond65, List.any_cons, List.any_nil, Bool.false_or,
    noShard65_17, noShard65_119, noShard65_33, noShard65_123, noShard65_2, noShard65_191, noShard65_1, noShard65_115, noShard65_125, noShard65_4, noShard65_223, noShard65_8, noShard65_239, noShard65_0, noShard65_207]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_17 :
    (shardArms 119 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_33 :
    (shardArms 119 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_123 :
    (shardArms 119 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_2 :
    (shardArms 119 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_191 :
    (shardArms 119 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_65 :
    (shardArms 119 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_125 :
    (shardArms 119 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_4 :
    (shardArms 119 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_223 :
    (shardArms 119 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_8 :
    (shardArms 119 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_239 :
    (shardArms 119 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_97 :
    (shardArms 119 97).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_127 :
    (shardArms 119 127).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_6 :
    (shardArms 119 6).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard119_255 :
    (shardArms 119 255).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond119 : fresh (lowInputs ++ [119]) = [17, 33, 123, 2, 191, 65, 125, 4, 223, 8, 239, 97, 127, 6, 255] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch119 : (branchArms 119).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond119, List.any_cons, List.any_nil, Bool.false_or,
    noShard119_17, noShard119_33, noShard119_123, noShard119_2, noShard119_191, noShard119_65, noShard119_125, noShard119_4, noShard119_223, noShard119_8, noShard119_239, noShard119_97, noShard119_127, noShard119_6, noShard119_255]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_17 :
    (shardArms 123 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_119 :
    (shardArms 123 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_33 :
    (shardArms 123 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_2 :
    (shardArms 123 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_191 :
    (shardArms 123 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_65 :
    (shardArms 123 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_125 :
    (shardArms 123 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_4 :
    (shardArms 123 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_223 :
    (shardArms 123 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_81 :
    (shardArms 123 81).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_127 :
    (shardArms 123 127).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_8 :
    (shardArms 123 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_239 :
    (shardArms 123 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_10 :
    (shardArms 123 10).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard123_255 :
    (shardArms 123 255).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond123 : fresh (lowInputs ++ [123]) = [17, 119, 33, 2, 191, 65, 125, 4, 223, 81, 127, 8, 239, 10, 255] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch123 : (branchArms 123).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond123, List.any_cons, List.any_nil, Bool.false_or,
    noShard123_17, noShard123_119, noShard123_33, noShard123_2, noShard123_191, noShard123_65, noShard123_125, noShard123_4, noShard123_223, noShard123_81, noShard123_127, noShard123_8, noShard123_239, noShard123_10, noShard123_255]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_17 :
    (shardArms 125 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_119 :
    (shardArms 125 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_33 :
    (shardArms 125 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_123 :
    (shardArms 125 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_2 :
    (shardArms 125 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_191 :
    (shardArms 125 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_49 :
    (shardArms 125 49).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_127 :
    (shardArms 125 127).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_65 :
    (shardArms 125 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_4 :
    (shardArms 125 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_223 :
    (shardArms 125 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_8 :
    (shardArms 125 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_239 :
    (shardArms 125 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_12 :
    (shardArms 125 12).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard125_255 :
    (shardArms 125 255).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond125 : fresh (lowInputs ++ [125]) = [17, 119, 33, 123, 2, 191, 49, 127, 65, 4, 223, 8, 239, 12, 255] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch125 : (branchArms 125).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond125, List.any_cons, List.any_nil, Bool.false_or,
    noShard125_17, noShard125_119, noShard125_33, noShard125_123, noShard125_2, noShard125_191, noShard125_49, noShard125_127, noShard125_65, noShard125_4, noShard125_223, noShard125_8, noShard125_239, noShard125_12, noShard125_255]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_17 :
    (shardArms 191 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_119 :
    (shardArms 191 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_33 :
    (shardArms 191 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_123 :
    (shardArms 191 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_2 :
    (shardArms 191 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_65 :
    (shardArms 191 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_125 :
    (shardArms 191 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_4 :
    (shardArms 191 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_223 :
    (shardArms 191 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_21 :
    (shardArms 191 21).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_255 :
    (shardArms 191 255).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_8 :
    (shardArms 191 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_239 :
    (shardArms 191 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard191_41 :
    (shardArms 191 41).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond191 : fresh (lowInputs ++ [191]) = [17, 119, 33, 123, 2, 65, 125, 4, 223, 21, 255, 8, 239, 41] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch191 : (branchArms 191).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond191, List.any_cons, List.any_nil, Bool.false_or,
    noShard191_17, noShard191_119, noShard191_33, noShard191_123, noShard191_2, noShard191_65, noShard191_125, noShard191_4, noShard191_223, noShard191_21, noShard191_255, noShard191_8, noShard191_239, noShard191_41]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_17 :
    (shardArms 223 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_119 :
    (shardArms 223 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_33 :
    (shardArms 223 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_123 :
    (shardArms 223 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_2 :
    (shardArms 223 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_191 :
    (shardArms 223 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_19 :
    (shardArms 223 19).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_255 :
    (shardArms 223 255).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_65 :
    (shardArms 223 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_125 :
    (shardArms 223 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_4 :
    (shardArms 223 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_8 :
    (shardArms 223 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_239 :
    (shardArms 223 239).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard223_73 :
    (shardArms 223 73).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond223 : fresh (lowInputs ++ [223]) = [17, 119, 33, 123, 2, 191, 19, 255, 65, 125, 4, 8, 239, 73] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch223 : (branchArms 223).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond223, List.any_cons, List.any_nil, Bool.false_or,
    noShard223_17, noShard223_119, noShard223_33, noShard223_123, noShard223_2, noShard223_191, noShard223_19, noShard223_255, noShard223_65, noShard223_125, noShard223_4, noShard223_8, noShard223_239, noShard223_73]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_17 :
    (shardArms 239 17).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_119 :
    (shardArms 239 119).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_33 :
    (shardArms 239 33).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_123 :
    (shardArms 239 123).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_2 :
    (shardArms 239 2).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_191 :
    (shardArms 239 191).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_35 :
    (shardArms 239 35).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_255 :
    (shardArms 239 255).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_65 :
    (shardArms 239 65).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_125 :
    (shardArms 239 125).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_4 :
    (shardArms 239 4).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_223 :
    (shardArms 239 223).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_69 :
    (shardArms 239 69).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noShard239_8 :
    (shardArms 239 8).any armHits = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactSecond239 : fresh (lowInputs ++ [239]) = [17, 119, 33, 123, 2, 191, 35, 255, 65, 125, 4, 223, 69, 8] :=
  by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem noBranch239 : (branchArms 239).any armHits = false := by
  unfold branchArms
  simp only [List.any_flatMap, exactSecond239, List.any_cons, List.any_nil, Bool.false_or,
    noShard239_17, noShard239_119, noShard239_33, noShard239_123, noShard239_2, noShard239_191, noShard239_35, noShard239_255, noShard239_65, noShard239_125, noShard239_4, noShard239_223, noShard239_69, noShard239_8]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exactFirst : firstCases = [2, 4, 8, 17, 33, 65, 119, 123, 125, 191, 223, 239] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem check_eq_false : check = false := by
  simp only [check, exactFirst, List.any_cons, List.any_nil, Bool.false_or, noBranch2, noBranch4, noBranch8, noBranch17, noBranch33, noBranch65, noBranch119, noBranch123, noBranch125, noBranch191, noBranch223, noBranch239]

end

end PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck

theorem PEqualNP.Outside.V_meta_71225__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 5
    (fun x : Fin 5 → Bool => (67583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5
    (fun x : Fin 5 → Bool => (67583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_71225__k9_aux.Composition.upper,
   PEqualNP.Outside.V_meta_71225__k9_aux.Composition.lower PEqualNP.Outside.V_meta_71225__k9_aux.Reflect.noSignedFive
      PEqualNP.Outside.V_meta_71225__k9_aux.Reflect.coverReps PEqualNP.Outside.V_meta_71225__k9_aux.MonotoneCheck.check_eq_false⟩
