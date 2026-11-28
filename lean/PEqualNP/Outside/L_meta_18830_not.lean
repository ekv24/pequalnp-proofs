import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18830_not.LibraryCrown

abbrev Gates := ℕ → Bool × ℕ × ℕ

def bin (op a b : Bool) := if op then a && b else a || b

def val (S : Finset ℕ) (g : Gates) (x : ℕ → Bool) (w : ℕ) : Bool :=
  if w ∈ S then bin (g w).1
    (if (g w).2.1 < w then val S g x (g w).2.1 else false)
    (if (g w).2.2 < w then val S g x (g w).2.2 else false)
  else x w
termination_by w

def Good (H : ℕ) (S : Finset ℕ) (g : Gates) : Prop :=
  ∀ w ∈ S, H ≤ w ∧ (g w).2.1 < w ∧ (g w).2.2 < w

theorem vin {S : Finset ℕ} {g : Gates} {x : ℕ → Bool} {w H : ℕ} (h : Good H S g) (hw : w ∈ S) :
    val S g x w = bin (g w).1 (val S g x (g w).2.1) (val S g x (g w).2.2) := by
  rw [val, ite_eq_left hw, ite_eq_left (h w hw).2.1, ite_eq_left (h w hw).2.2]

theorem vout {S : Finset ℕ} {g : Gates} {x : ℕ → Bool} {w : ℕ} (hw : w ∉ S) : val S g x w = x w := by
  rw [val, ite_eq_right hw]

def lport (i : ℕ) := 2 * i + 2

def rport (i : ℕ) := 2 * i + 3

def point (M : Finset ℕ) (u v w : ℕ) : Bool :=
  decide (w = 0 ∨ w = lport u ∨ w = rport v ∨ (u ∉ M ∧ w = rport u) ∨ (v ∉ M ∧ w = lport v))

def Solves (K M S : Finset ℕ) (g : Gates) (o : ℕ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) o = decide (u ≠ v)

def Dark (K S : Finset ℕ) (g : Gates) (w : ℕ) : Prop :=
  ∀ i ∈ K, val S g (point ∅ i i) w = false

def Normal (K S : Finset ℕ) (g : Gates) : Prop :=
  ∀ w ∈ S, Dark K S g (g w).2.1 ∨ Dark K S g (g w).2.2 → Dark K S g w

def Alias (K M S : Finset ℕ) (g : Gates) (w : ℕ) : Prop :=
  ∃ t < w, ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) w = val S g (point M u v) t

theorem nrDiag (M : Finset ℕ) (i : ℕ) : point M i i = point ∅ i i := by
  funext w
  unfold point
  congr 1
  apply propext
  tauto

def nrAlias (t b w : ℕ) := if w = t then b else w

theorem nrAliasLe {b t : ℕ} (hb : b < t) (w : ℕ) : nrAlias t b w ≤ w := by
  by_cases hw : w = t <;> simp [nrAlias, hw, hb.le]

def nrSet (S : Finset ℕ) (t f : ℕ) := insert f (S.erase t)

def nrGate (g : Gates) (t b d o f : ℕ) : Gates := fun w =>
  if w = f then (false, d, nrAlias t b o)
  else ((g w).1, nrAlias t b (g w).2.1, nrAlias t b (g w).2.2)

theorem nrEval {H t b d o f : ℕ} {S : Finset ℕ} {g : Gates}
    (hg : Good H S g) (hT : Good H (nrSet S t f) (nrGate g t b d o f)) (hb : b < t)
    (hv : ∀ x, val S g x t = (val S g x d || val S g x b)) (x : ℕ → Bool) (w : ℕ) :
    w < f → (w < t ∨ val S g x d = false) →
      val (nrSet S t f) (nrGate g t b d o f) x (nrAlias t b w) = val S g x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwf hx
    by_cases hwt : w = t
    · subst w
      have hd : val S g x d = false := hx.resolve_left (Nat.lt_irrefl _)
      have hB := ih b hb (hb.trans hwf) (Or.inl hb)
      simpa [nrAlias, hb.ne, hv x, hd] using hB
    · rw [show nrAlias t b w = w by simp [nrAlias, hwt]]
      by_cases hw : w ∈ S
      · have hnew : w ∈ nrSet S t f := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwt, hw⟩)
        rw [vin hT hnew, vin hg hw]
        simp only [nrGate, ite_eq_right hwf.ne]
        have hrec (c : ℕ) (hc : c < w) := ih c hc (hc.trans hwf) (hx.imp_left (fun h => hc.trans h))
        rw [hrec _ (hg w hw).2.1, hrec _ (hg w hw).2.2]
      · have hnew : w ∉ nrSet S t f := by simp [nrSet, hwf.ne, hw]
        rw [vout hnew, vout hw]

theorem nrChoice {K S : Finset ℕ} {g : Gates} {H t : ℕ} (hg : Good H S g) (ht : t ∈ S)
    (hc : Dark K S g (g t).2.1 ∨ Dark K S g (g t).2.2) (hn : ¬Dark K S g t) :
    ∃ d b : ℕ, d < t ∧ b < t ∧ Dark K S g d ∧
      ∀ x, val S g x t = (val S g x d || val S g x b) := by
  have hop : (g t).1 = false := by
    cases hh : (g t).1 with
    | false => rfl
    | true =>
      exfalso
      apply hn
      intro i hi
      rw [vin hg ht, hh]
      rcases hc with hd | hd <;> simp [bin, hd i hi]
  rcases hc with hd | hd
  · refine ⟨(g t).2.1, (g t).2.2, (hg t ht).2.1, (hg t ht).2.2, hd, ?_⟩
    intro x
    rw [vin hg ht, hop]
    rfl
  · refine ⟨(g t).2.2, (g t).2.1, (hg t ht).2.2, (hg t ht).2.1, hd, ?_⟩
    intro x
    rw [vin hg ht, hop]
    exact Bool.or_comm _ _

noncomputable def nrLit (K S : Finset ℕ) (g : Gates) : Finset ℕ := by
  classical
  exact S.filter (fun w => ¬Dark K S g w)

theorem nrStep {K M S : Finset ℕ} {g : Gates} {H o : ℕ}
    (hg : Good H S g) (hs : Solves K M S g o) (hn : ¬Normal K S g) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good H T h ∧ Solves K M T h p ∧
      T.card ≤ S.card ∧ (nrLit K T h).card < (nrLit K S g).card := by
  classical
  unfold Normal at hn
  push Not at hn
  obtain ⟨t, ht, hc, hnt⟩ := hn
  obtain ⟨d, b, hdt, hbt, hdark, hv⟩ := nrChoice hg ht hc hnt
  let f := S.sup id + o + H + 1
  have hf (w : ℕ) (hw : w ∈ S) : w < f := by
    have hh : id w ≤ S.sup id := Finset.le_sup hw
    change w ≤ S.sup id at hh
    dsimp [f]
    omega
  have hof : o < f := by dsimp [f]; omega
  have hHf : H ≤ f := by dsimp [f]; omega
  have hdf : d < f := hdt.trans (hf t ht)
  let T := nrSet S t f
  let h := nrGate g t b d o f
  have hT : Good H T h := by
    intro w hw
    change w ∈ insert f (S.erase t) at hw
    rcases Finset.mem_insert.mp hw with he | he
    · subst w
      simpa [h, nrGate] using And.intro hHf (And.intro hdf ((nrAliasLe hbt o).trans_lt hof))
    · have hws := (Finset.mem_erase.mp he).2
      have hwf := (hf w hws).ne
      obtain ⟨hH, ha, hb⟩ := hg w hws
      simpa [h, nrGate, hwf] using And.intro hH (And.intro ((nrAliasLe hbt _).trans_lt ha) ((nrAliasLe hbt _).trans_lt hb))
  have heq (x : ℕ → Bool) (w : ℕ) (hwf : w < f) (hx : w < t ∨ val S g x d = false) :
      val T h x (nrAlias t b w) = val S g x w :=
    nrEval hg hT hbt hv x w hwf hx
  have hdeq (x : ℕ → Bool) : val T h x d = val S g x d := by
    simpa only [nrAlias, ite_eq_right hdt.ne] using heq x d hdf (Or.inl hdt)
  have hfT : f ∈ T := Finset.mem_insert_self _ _
  have hfeq (x : ℕ → Bool) : val T h x f = (val S g x d || val T h x (nrAlias t b o)) := by
    rw [vin hT hfT]
    simp [h, nrGate, bin, hdeq]
  have hsol : Solves K M T h f := by
    intro u hu v hw
    let x := point M u v
    change val T h x f = _
    rw [hfeq]
    cases hdx : val S g x d with
    | false =>
      rw [Bool.false_or, heq x o hof (Or.inr hdx)]
      exact hs u hu v hw
    | true =>
      have huv : u ≠ v := by
        intro he
        have hx : x = point ∅ u u := by change point M u v = _; rw [← he, nrDiag]
        rw [hx, hdark u hu] at hdx
        contradiction
      simp [huv]
  have hfdark : Dark K T h f := by
    intro i hi
    simpa only [nrDiag M i, ne_self_iff_false, decide_false] using hsol i hi i hi
  have hsub : nrLit K T h ⊆ (nrLit K S g).erase t := by
    intro w hw
    obtain ⟨hwT, hnw⟩ := Finset.mem_filter.mp hw
    rcases Finset.mem_insert.mp hwT with he | he
    · exact (hnw (he ▸ hfdark)).elim
    · obtain ⟨hwt, hws⟩ := Finset.mem_erase.mp he
      apply Finset.mem_erase.mpr
      refine ⟨hwt, Finset.mem_filter.mpr ⟨hws, ?_⟩⟩
      intro hd
      apply hnw
      intro i hi
      have hval := heq (point ∅ i i) w (hf w hws) (Or.inr (hdark i hi))
      simpa only [nrAlias, ite_eq_right hwt, hd i hi] using hval
  have hcs : T.card ≤ S.card := by
    exact (Finset.card_insert_le f (S.erase t)).trans (Finset.card_erase_add_one ht).le
  have htLit : t ∈ nrLit K S g := Finset.mem_filter.mpr ⟨ht, hnt⟩
  exact ⟨T, h, f, hT, hsol, hcs, (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem htLit)⟩

theorem nrNormalize {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ,
      Good (2*n+2) T h ∧ Solves K M T h p ∧ Normal K T h ∧ T.card ≤ S.card := by
  classical
  generalize hq : (nrLit K S g).card = q
  induction q using Nat.strong_induction_on generalizing S g o with
  | ind q ih =>
    by_cases hn : Normal K S g
    · exact ⟨S, g, o, hg, hs, hn, le_rfl⟩
    · obtain ⟨T, h, p, hT, hsol, hle, hlt⟩ := nrStep hg hs hn
      obtain ⟨U, k, a, hU, hsol', hnorm, hle'⟩ := ih _ (hlt.trans_le hq.le) hT hsol rfl
      exact ⟨U, k, a, hU, hsol', hnorm, hle'.trans hle⟩

def crPort (b : Bool) (i : ℕ) := if b then rport i else lport i

def crOriented (M : Finset ℕ) (b : Bool) (u v : ℕ) := if b then point M v u else point M u v

def crSide (M : Finset ℕ) (b : Bool) (u w : ℕ) := w = crPort b u ∨ (u ∉ M ∧ w = crPort (!b) u)

theorem crHit {M : Finset ℕ} {b : Bool} {u v w : ℕ} : crOriented M b u v w = true ↔ w = 0 ∨ crSide M b u w ∨ crSide M (!b) v w := by
  cases b <;> simp [crOriented, point, crSide, crPort] <;> tauto

theorem crEq {b c : Bool} {i j : ℕ} : crPort b i = crPort c j ↔ b = c ∧ i = j := by
  cases b <;> cases c <;> simp [crPort, lport, rport] <;> omega

theorem crNeZero (b : Bool) (i : ℕ) : crPort b i ≠ 0 := by cases b <;> simp [crPort, lport, rport]

theorem crDiag {i w : ℕ} {b : Bool} : point ∅ i i w = true ↔ w = 0 ∨ w = crPort b i ∨ w = crPort (!b) i := by
  cases b <;> simp [point, crPort] <;> tauto

theorem crDiagM {M : Finset ℕ} {i : ℕ} : point M i i = point ∅ i i := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [point]; tauto

theorem crSolve {K M S : Finset ℕ} {g : Gates} {o : ℕ} (hs : Solves K M S g o) {b : Bool} {i j : ℕ} (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) : val S g (crOriented M b i j) o = true := by
  cases b <;> simp [crOriented, hs i hi j hj, hs j hj i hi, hij, Ne.symm hij]

theorem crDout {K M S : Finset ℕ} {g : Gates} {o : ℕ} (hs : Solves K M S g o) {i : ℕ} (hi : i ∈ K) : val S g (point ∅ i i) o = false := by simpa [crDiagM] using hs i hi i hi

theorem crAgainst {M : Finset ℕ} {b : Bool} {i j w : ℕ} (hi : i ∈ M) (hw : w ≠ crPort b i) (hx : crOriented M b i j w = true) : point ∅ j j w = true := by
  apply (crDiag (b := b)).2
  rw [crHit] at hx
  simp [crSide, hi, hw] at hx
  tauto

theorem crOff {M : Finset ℕ} {b : Bool} {i j : ℕ} (hi : i ∈ M) (hij : i ≠ j) : crOriented M b i j (crPort (!b) i) = false := by
  apply Bool.eq_false_iff.mpr
  simp [crHit, crSide, crEq, crNeZero, hi, hij]

theorem crGone {M : Finset ℕ} {b : Bool} {i u v : ℕ} (hu : u ≠ i) (hv : v ≠ i) : point M u v (crPort b i) = false := by
  cases b <;> simp [crPort, point, lport, rport] <;> omega

theorem crDiagPort (b : Bool) (i : ℕ) : point ∅ i i (crPort b i) = true := (crDiag (b := b)).2 (Or.inr (Or.inl rfl))

theorem crMerge {M : Finset ℕ} {b : Bool} {i u v : ℕ} (hp : point (M.erase i) u v (crPort b i) = true) {w : ℕ} (hw : point ∅ i i w = true) : point (M.erase i) u v w = true := by
  have h : u = i ∨ v = i := by by_contra! h; simp [crGone h.1 h.2] at hp
  rcases h with rfl | rfl <;> rcases (crDiag (b := false)).1 hw with rfl | rfl | rfl <;> simp [point, crPort]

def crReads (g : Gates) (t p : ℕ) := (g t).2.1 = p ∨ (g t).2.2 = p

theorem crView {g : Gates} {t p : ℕ} (h : crReads g t p) : ∃ W, ((g t).2.1 = p ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = p) := by
  rcases h with h | h
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨rfl, h⟩⟩

theorem crEval {H S g t p W} (hg : Good H S g) (ht : t ∈ S) (hf : ((g t).2.1 = p ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = p)) (x : ℕ → Bool) : val S g x t = bin (g t).1 (val S g x p) (val S g x W) := by
  rw [vin hg ht]; rcases hf with h | h <;> rw [h.1, h.2]
  cases (g t).1 <;> simp [bin, Bool.and_comm, Bool.or_comm]

theorem crLess {H S g t p W} (hg : Good H S g) (ht : t ∈ S) (hf : ((g t).2.1 = p ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = p)) : p < t ∧ W < t := by
  obtain ⟨_, ha, hb⟩ := hg t ht
  rcases hf with h | h <;> grind

theorem crCut {H S g} (hg : Good H S g) {x y : ℕ → Bool} {B : ℕ → Prop} {d : ℕ}
    (hraw : ∀ w, ¬B w → w ∉ S → x w = true → y w = true)
    (hgate : ∀ w ∈ S, w ≤ d → ¬B w → (B (g w).2.1 ∨ B (g w).2.2) → val S g x w = true → val S g y w = true)
    {w : ℕ} (hd : w ≤ d) (hw : ¬B w) (hx : val S g x w = true) : val S g y w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hS : w ∈ S
    · by_cases ha : B (g w).2.1 ∨ B (g w).2.2
      · exact hgate w hS hd hw ha hx
      · push Not at ha
        obtain ⟨_, hl, hr⟩ := hg w hS
        have l := ih _ hl (by omega) ha.1
        have r := ih _ hr (by omega) ha.2
        rw [vin hg hS] at hx ⊢
        cases ho : (g w).1 <;> simp [bin, ho] at hx ⊢ <;> tauto
    · rw [vout hS] at hx ⊢; exact hraw _ hw hS hx

theorem crMono {H S g} (hg : Good H S g) {x y : ℕ → Bool} (h : ∀ w, x w = true → y w = true) {w : ℕ} (hx : val S g x w = true) : val S g y w = true :=
  crCut (B := fun _ => False) hg (fun w _ _ => h w) (by simp) (Nat.le_refl _) (by simp) hx

theorem crRaw {n S g i} (hg : Good (2*n+2) S g) (hi : i ∈ Finset.range n) (b : Bool) : crPort b i ∉ S := by
  intro h; have hz := (hg _ h).1; have := Finset.mem_range.mp hi
  cases b <;> simp [crPort, lport, rport] at hz <;> omega

theorem crZero {n S g} (hg : Good (2*n+2) S g) : 0 ∉ S := by intro h; have := (hg _ h).1; omega

theorem crTwo {K : Finset ℕ} {i : ℕ} (hi : i ∈ K) (h3 : 3 ≤ K.card) : ∃ j ∈ K, ∃ k ∈ K, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  have hc : 1 < (K.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hc
  exact ⟨j, (Finset.mem_erase.mp hj).2, k, (Finset.mem_erase.mp hk).2, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hk).1, hjk⟩

theorem crOutput {K M S g o i j} (hs : Solves K M S g o) (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) : o ∈ S := by
  by_contra ho
  have hx := crSolve (b := false) hs hi hj hij
  rw [vout ho, crHit] at hx
  have a := crDout hs hi; have b := crDout hs hj
  rw [vout ho] at a b
  have aux (u : ℕ) (hu : point ∅ u u o = false) : ¬ (o = 0 ∨ o = crPort false u ∨ o = crPort true u) := fun h => by have := (crDiag (b := false)).2 h; simp_all
  have := aux i a; have := aux j b
  simp [crSide] at hx; tauto

theorem crSeen {n K M S g o i j} (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hi : i ∈ M) (him : i ∈ K) (hin : i ∈ Finset.range n) (hj : j ∈ K) (hij : i ≠ j) (b : Bool) : ∃ t ∈ S, crReads g t (crPort b i) := by
  by_contra! h
  have hout := crOutput hs him hj hij
  have ho : o ≠ crPort b i := fun e => crRaw hg hin b (e ▸ hout)
  have hz := crCut (B := fun w => w = crPort b i) hg (fun _ hw _ => crAgainst hi hw) (fun w hw _ _ hr => False.elim (h w hw hr)) (Nat.le_refl o) ho (crSolve (b := b) hs him hj hij)
  simp [crDout hs hj] at hz

theorem crKilled {n K M S g w p} (hg : Good (2*n+2) S g) (hw : w ∈ S) (hr : crReads g w p) (hz : ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) p = false) : Alias K M S g w := by
  obtain ⟨W, hf⟩ := crView hr
  obtain ⟨hp, hW⟩ := crLess hg hw hf
  cases he : (g w).1
  · refine ⟨W, hW, fun u hu v hv => ?_⟩; simp [crEval hg hw hf, hz u hu v hv, he, bin]
  · refine ⟨p, hp, fun u hu v hv => ?_⟩; simp [crEval hg hw hf, hz u hu v hv, he, bin]

theorem crDeadPort {n S g i w} {K M : Finset ℕ} (hg : Good (2*n+2) S g) (hin : i ∈ Finset.range n) (hw : w ∈ S) {b : Bool} (hr : crReads g w (crPort b i)) : Alias (K.erase i) (M.erase i) S g w := by
  apply crKilled hg hw hr
  intro u hu v hv; exact (vout (crRaw hg hin b)).trans (crGone (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1)

theorem crFour {S : Finset ℕ} {A : ℕ → Prop} {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (aa : A a) (ab : A b) (ac : A c) (ad : A d) : ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, A w := by
  refine ⟨{a,b,c,d}, ?_, ?_, ?_⟩
  · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · simp [hab, hac, had, hbc, hbd, hcd]
  · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption

theorem crSame {H K M S g t p W} (hg : Good H S g) (ht : t ∈ S) (hf : ((g t).2.1 = p ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = p)) (heq : ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) p = val S g (point M u v) W) : Alias K M S g t := by
  refine ⟨W, (crLess hg ht hf).2, fun u hu v hv => ?_⟩
  rw [crEval hg ht hf, heq u hu v hv]; cases (g t).1 <;> simp [bin]

theorem crPair {n K S g t i} {M : Finset ℕ} (hg : Good (2*n+2) S g) (hin : i ∈ Finset.range n) (ht : t ∈ S) (hL : crReads g t (crPort false i)) (hR : crReads g t (crPort true i)) : Alias K (M.erase i) S g t := by
  obtain ⟨W, hf⟩ := crView hL
  have he : W = crPort true i := by unfold crReads at hR; rcases hf with h | h <;> simp [h.1, h.2, crEq] at hR <;> exact hR
  subst W
  apply crSame hg ht hf
  intro u hu v hv; rw [vout (crRaw hg hin false), vout (crRaw hg hin true)]
  apply Bool.eq_iff_iff.mpr; constructor <;> intro h <;> exact crMerge h (crDiagPort _ i)

theorem crForce {n K M S g o i b t} (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hi : i ∈ M) (him : i ∈ K) (hin : i ∈ Finset.range n) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t) {j} (hj : j ∈ K) (hij : i ≠ j) : val S g (crOriented M b i j) t = true ∧ val S g (point ∅ j j) t = false := by
  have ho : o ≠ crPort b i := fun e => crRaw hg hin b (e ▸ crOutput hs him hj hij)
  have hh : ¬(val S g (crOriented M b i j) t = true → val S g (point ∅ j j) t = true) := by
    intro h
    have hz := crCut (B := fun w => w = crPort b i) hg (fun _ hw _ => crAgainst hi hw) (fun w hw _ _ hr => honly w hw hr ▸ h) (Nat.le_refl o) ho (crSolve (b := b) hs him hj hij)
    simp [crDout hs hj] at hz
  simpa using hh

theorem crRest {n M S g t W i b j} (hg : Good (2*n+2) S g) (hi : i ∈ M) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t) (hlt : W < t) (hne : W ≠ crPort b i) (hx : val S g (crOriented M b i j) W = true) (k : ℕ) : val S g (crOriented (M.erase i) b k j) W = true := by
  apply crCut (B := fun w => w = crPort b i) hg _ _ (Nat.le_refl W) hne hx
  · intro w hw _ hp
    rw [crHit] at hp ⊢
    simp [crSide, hi, hw] at hp
    simp [crSide]
    grind
  · intro w hw hle _ hr
    have := honly w hw hr; omega

theorem crNotBoth {g : Gates} {S : Finset ℕ} {i w : ℕ} (h : ¬∃ w ∈ S, crReads g w (crPort false i) ∧ crReads g w (crPort true i)) (hw : w ∈ S) {b : Bool} (hp : crReads g w (crPort b i)) : ¬crReads g w (crPort (!b) i) := by
  intro hq; apply h; refine ⟨w, hw, ?_⟩; cases b <;> simp_all

theorem crAndHard {n K M S g o i b t W} (hK : K ⊆ Finset.range n) (hi : i ∈ M) (him : i ∈ K) (h3 : 3 ≤ K.card)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K S g)
    (ht : t ∈ S) (hp : crReads g t (crPort b i)) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t)
    (hnq : ¬crReads g t (crPort (!b) i))
    (hf : ((g t).2.1 = crPort b i ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = crPort b i))
    (hop : (g t).1 = true) (hW : W ≠ crPort b i) (hd : val S g (point ∅ i i) W = false) :
    ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, Alias (K.erase i) (M.erase i) S g w := by
  have hin := hK him
  have hlt := (crLess hg ht hf).2
  have raw := crRaw hg hin b
  have qraw := crRaw hg hin (!b)
  obtain ⟨j, hj, k, hk, hji, hki, hjk⟩ := crTwo him h3
  have hpos (a : ℕ) (ha : a ∈ K) (hia : i ≠ a) : val S g (crOriented M b i a) W = true := by
    have h := (crForce hg hs hi him hin honly ha hia).1
    rw [crEval hg ht hf, hop] at h; exact (Bool.and_eq_true_iff.mp h).2
  have hgate : W ∈ S := by
    by_contra h
    have a := hpos j hj hji.symm; have c := hpos k hk hki.symm
    rw [vout h] at a c hd
    have hjd := (crDiag (b := b)).1 (crAgainst hi hW a)
    have hkd := (crDiag (b := b)).1 (crAgainst hi hW c)
    have h0 : W ≠ 0 := fun e => by simp [e, point] at hd
    rcases hjd with z | z | z <;> rcases hkd with y | y | y <;> first | exact h0 z | exact h0 y | exact hjk (crEq.mp (z.symm.trans y)).2
  have hOne (u : ℕ) (hu : u ∈ K.erase i) (v : ℕ) (hv : v ∈ K.erase i) : val S g (point (M.erase i) u v) W = true := by
    obtain ⟨hu', huK⟩ := Finset.mem_erase.mp hu
    obtain ⟨hv', hvK⟩ := Finset.mem_erase.mp hv
    cases b
    · exact crRest hg hi honly hlt hW (hpos v hvK hv'.symm) u
    · exact crRest hg hi honly hlt hW (hpos u huK hu'.symm) v
  have hAW : Alias (K.erase i) (M.erase i) S g W := by
    refine ⟨0, ?_, fun u hu v hv => ?_⟩
    · have := (hg W hgate).1; omega
    · simp [vout (crZero hg), point, hOne u hu v hv]
  have hDark : Dark K S g t := by
    intro a ha; rw [crEval hg ht hf, hop, vout raw]
    by_cases he : a = i
    · subst a; simp [hd, bin]
    · simp [crGone he he, bin]
  have hDead (u : ℕ) (hu : u ∈ K.erase i) (v : ℕ) (hv : v ∈ K.erase i) : val S g (point (M.erase i) u v) t = false := by
    simp [crEval hg ht hf, hop, bin, vout raw, crGone (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1]
  have hWq : ¬crReads g W (crPort (!b) i) := by
    intro h; obtain ⟨V, hv⟩ := crView h
    cases he : (g W).1
    · simp [crEval hg hgate hv, he, bin, vout qraw, crDiagPort] at hd
    · have hz := hpos j hj hji.symm
      simp [crEval hg hgate hv, he, bin, vout qraw, crOff hi hji.symm] at hz
  have ho : o ≠ t := by
    intro e; have hz := hs j hj k hk
    simp [e, hjk, crEval hg ht hf, hop, bin, vout raw, crGone hji hki] at hz
  have hor : o ≠ crPort b i := fun e => raw (e ▸ crOutput hs hj hk hjk)
  have hr : ∃ a ∈ S, crReads g a t ∧ ¬crReads g a (crPort (!b) i) := by
    by_contra! h
    have hnDark (a : ℕ) (ha : a ∈ S) (hat : crReads g a t) : Dark K S g a := by
      apply hn a ha; rcases hat with e | e
      · exact Or.inl (e ▸ hDark)
      · exact Or.inr (e ▸ hDark)
    have hz := crCut (B := fun w => w = crPort b i ∨ w = t) hg
      (fun _ hw _ => crAgainst hi (fun e => hw (Or.inl e)))
      (d := o) (x := crOriented M b i j) (y := point ∅ j j) (by
        intro a ha _ hao hr hx
        have hat : crReads g a t := by
          by_contra H
          have har : crReads g a (crPort b i) := by unfold crReads at H ⊢; tauto
          exact hao (Or.inr (honly a ha har))
        have haq := h a ha hat
        obtain ⟨V, hv⟩ := crView haq
        cases he : (g a).1
        · have hdi := hnDark a ha hat i him
          simp [crEval hg ha hv, he, bin, vout qraw, crDiagPort] at hdi
        · simp [crEval hg ha hv, he, bin, vout qraw, crOff hi hji.symm] at hx)
      (Nat.le_refl _) (not_or_intro hor ho) (crSolve (b := b) hs him hj hji.symm)
    simp [crDout hs hj] at hz
  obtain ⟨a, ha, hat, haq⟩ := hr
  obtain ⟨d, hdS, hdq⟩ := crSeen hg hs hi him hin hj hji.symm (!b)
  have hta : t < a := by obtain ⟨V, hv⟩ := crView hat; exact (crLess hg ha hv).1
  exact crFour hgate ht ha hdS (by omega) (by omega) (fun e => hWq (e ▸ hdq)) (by omega) (fun e => hnq (e ▸ hdq)) (fun e => haq (e ▸ hdq)) hAW (crDeadPort hg hin ht hp) (crKilled hg ha hat hDead) (crDeadPort hg hin hdS hdq)

theorem crUnique {n K M S g o i b t} (hK : K ⊆ Finset.range n) (hi : i ∈ M) (him : i ∈ K) (h3 : 3 ≤ K.card)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K S g)
    (ht : t ∈ S) (hp : crReads g t (crPort b i)) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t)
    (hnq : ¬crReads g t (crPort (!b) i)) :
    (∃ w ∈ S, Alias K (M.erase i) S g w) ∨ ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, Alias (K.erase i) (M.erase i) S g w := by
  obtain ⟨W, hf⟩ := crView hp
  have hin := hK him
  have raw := crRaw hg hin b
  by_cases he : W = crPort b i
  · exact Or.inl ⟨t, ht, crSame hg ht hf (fun _ _ _ _ => congrArg _ he.symm)⟩
  have hsoft (hd : val S g (point ∅ i i) W = true) (u v : ℕ) (h : val S g (point (M.erase i) u v) (crPort b i) = true) : val S g (point (M.erase i) u v) W = true := by
    rw [vout raw] at h; exact crMono hg (fun _ => crMerge h) hd
  cases hop : (g t).1
  · have hnd : ¬Dark K S g W := by
      intro hd
      have hh : Dark K S g t := by
        apply hn t ht; rcases hf with h | h
        · exact Or.inr (h.2 ▸ hd)
        · exact Or.inl (h.1 ▸ hd)
      have h := hh i him
      simp [crEval hg ht hf, hop, bin, vout raw, crDiagPort] at h
    unfold Dark at hnd; push Not at hnd
    obtain ⟨a, ha, hwa⟩ := hnd
    have e : a = i := by
      by_contra h
      have hz := (crForce hg hs hi him hin honly ha (Ne.symm h)).2
      simp [crEval hg ht hf, hop, bin, hwa] at hz
    subst a
    refine Or.inl ⟨t, ht, W, (crLess hg ht hf).2, fun u hu v hv => ?_⟩
    rw [crEval hg ht hf, hop]
    have h := hsoft (by simpa using hwa) u v
    cases e : val S g (point (M.erase i) u v) (crPort b i) <;> simp_all [bin]
  · cases hd : val S g (point ∅ i i) W
    · exact Or.inr (crAndHard hK hi him h3 hg hs hn ht hp honly hnq hf hop he hd)
    · refine Or.inl ⟨t, ht, crPort b i, (crLess hg ht hf).1, fun u hu v hv => ?_⟩
      rw [crEval hg ht hf, hop]
      have h := hsoft hd u v
      cases e : val S g (point (M.erase i) u v) (crPort b i) <;> simp_all [bin]

theorem crStep {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o i : ℕ} (hK : K ⊆ Finset.range n) (hM : M ⊆ K) (hi : i ∈ M) (h3 : 3 ≤ K.card) (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K S g) : (∃ w ∈ S, Alias K (M.erase i) S g w) ∨ ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, Alias (K.erase i) (M.erase i) S g w := by
  have him := hM hi
  have hin := hK him
  by_cases hp : ∃ w ∈ S, crReads g w (crPort false i) ∧ crReads g w (crPort true i)
  · obtain ⟨w, hw, hl, hr⟩ := hp
    exact Or.inl ⟨w, hw, crPair hg hin hw hl hr⟩
  obtain ⟨j, hj, _, _, hji, _, _⟩ := crTwo him h3
  obtain ⟨a, ha, al⟩ := crSeen hg hs hi him hin hj hji.symm false
  obtain ⟨c, hc, cr⟩ := crSeen hg hs hi him hin hj hji.symm true
  by_cases au : ∀ w ∈ S, crReads g w (crPort false i) → w = a
  · exact crUnique hK hi him h3 hg hs hn ha al au (crNotBoth hp ha al)
  by_cases cu : ∀ w ∈ S, crReads g w (crPort true i) → w = c
  · exact crUnique hK hi him h3 hg hs hn hc cr cu (crNotBoth hp hc cr)
  push Not at au cu
  obtain ⟨b, hb, bl, hba⟩ := au
  obtain ⟨d, hd, dr, hdc⟩ := cu
  have dis : ∀ x ∈ S, crReads g x (crPort false i) → ∀ y, crReads g y (crPort true i) → x ≠ y := by
    intro x hx hl y hr e; subst y; exact hp ⟨_, hx, hl, hr⟩
  exact Or.inr (crFour ha hb hc hd hba.symm (dis a ha al c cr) (dis a ha al d dr) (dis b hb bl c cr) (dis b hb bl d dr) hdc.symm (crDeadPort hg hin ha al) (crDeadPort hg hin hb bl) (crDeadPort hg hin hc cr) (crDeadPort hg hin hd dr))

def bypass (F : Finset ℕ) (r : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w ∈ F ∧ r w < w then bypass F r (r w) else w
termination_by w

theorem bypass_le (F : Finset ℕ) (r : ℕ → ℕ) (w : ℕ) : bypass F r w ≤ w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [bypass]
    split_ifs with hw
    · exact (ih _ hw.2).trans hw.2.le
    · rfl

theorem prune {H : ℕ} {K M S F : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good H S g) (hs : Solves K M S g o) (_hF : F ⊆ S) (ha : ∀ w ∈ F, Alias K M S g w) :
    ∃ h : Gates, ∃ p : ℕ, Good H (S \ F) h ∧ Solves K M (S \ F) h p := by
  classical
  let r (w : ℕ) := if hw : w ∈ F then (ha w hw).choose else w
  have hr w (hw : w ∈ F) : r w < w ∧ ∀ u ∈ K, ∀ v ∈ K,
      val S g (point M u v) w = val S g (point M u v) (r w) := by
    simpa only [r, dite_eq_left hw] using (ha w hw).choose_spec
  let d := bypass F r
  let h (w : ℕ) := ((g w).1, d (g w).2.1, d (g w).2.2)
  have hh : Good H (S \ F) h := by
    intro w hw
    have hw' := hg w (Finset.mem_sdiff.mp hw).1
    exact ⟨hw'.1, (bypass_le ..).trans_lt hw'.2.1, (bypass_le ..).trans_lt hw'.2.2⟩
  refine ⟨h, d o, hh, ?_⟩
  intro u hu v hv
  suffices ∀ w, val (S \ F) h (point M u v) (d w) = val S g (point M u v) w by
    rw [this, hs u hu v hv]
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hf : w ∈ F
    · have he : d w = d (r w) := by rw [show d w = bypass F r w from rfl, bypass, ite_eq_left ⟨hf, (hr w hf).1⟩]
      rw [he, ih _ (hr w hf).1, (hr w hf).2 u hu v hv]
    · have he : d w = w := by rw [show d w = bypass F r w from rfl, bypass, ite_eq_right (fun h => hf h.1)]
      rw [he]
      by_cases hw : w ∈ S
      · rw [vin hh (Finset.mem_sdiff.mpr ⟨hw, hf⟩), vin hg hw]
        change bin _ (val _ _ _ (d _)) (val _ _ _ (d _)) = _
        rw [ih _ (hg w hw).2.1, ih _ (hg w hw).2.2]
      · rw [vout hw, vout (fun (e : w ∈ S \ F) => hw (Finset.mem_sdiff.mp e).1)]

theorem bin_mono {op a b c d : Bool} (ha : a = true → c = true) (hb : b = true → d = true) :
    bin op a b = true → bin op c d = true := by
  cases op <;> simp [bin] <;> tauto

theorem val_mono {H S g} (hg : Good H S g) {x y : ℕ → Bool} (hxy : ∀ w, x w = true → y w = true) :
    ∀ w, val S g x w = true → val S g y w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ S
    · rw [vin hg hw, vin hg hw]
      exact bin_mono (ih _ (hg w hw).2.1) (ih _ (hg w hw).2.2)
    · simpa only [vout hw] using hxy w

theorem point_grow {M : Finset ℕ} {i u v w : ℕ} (ht : point M u v w = true) :
    point (M.erase i) u v w = true := by
  simp [point] at ht ⊢
  tauto

theorem point_diag (M : Finset ℕ) (i w : ℕ) : point M i i w = point ∅ i i w := by
  unfold point
  rw [decide_eq_decide]
  simp only [Finset.notMem_empty]
  tauto

theorem merge_solves {H K M S g o} (hg : Good H S g) (hs : Solves K M S g o) (i : ℕ) :
    Solves K (M.erase i) S g o := by
  intro u hu v hv
  have h0 := hs u hu v hv
  by_cases huv : u = v
  · subst v
    simpa only [funext (point_diag M u), funext (point_diag (M.erase i) u)] using h0
  · simpa only [decide_eq_true huv] using val_mono hg (fun _ => point_grow) o (by simpa [huv] using h0)

theorem delete_solves {H K M S g o} (hg : Good H S g) (hs : Solves K M S g o) (i : ℕ) :
    Solves (K.erase i) (M.erase i) S g o := by
  intro u hu v hv
  exact merge_solves hg hs i u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)

def plug (g : Gates) (z : ℕ) (t : Bool × ℕ × ℕ) : Gates := fun w => if w = z then t else g w

theorem plug_good {S H g} (hg : Good H S g) {z a b : ℕ} (hz : z ∉ S)
    (hzH : H ≤ z) (ha : a < z) (hb : b < z) (op : Bool) :
    Good H (insert z S) (plug g z (op, a, b)) := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · simpa [plug] using And.intro hzH (And.intro ha hb)
  · have hne : w ≠ z := fun e => hz (e ▸ hw)
    simpa [plug, hne] using hg w hw

theorem plug_old {S H g} (hg : Good H S g) {z a b : ℕ} {op : Bool}
    (hg' : Good H (insert z S) (plug g z (op,a,b))) (x : ℕ → Bool) (w : ℕ) (hw : w < z) :
    val (insert z S) (plug g z (op,a,b)) x w = val S g x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have hn := Nat.ne_of_lt hw
    by_cases h : w ∈ S
    · rw [vin hg' (Finset.mem_insert_of_mem h), vin hg h]
      simp only [plug, ite_eq_right hn]
      rw [ih _ (hg w h).2.1 ((hg w h).2.1.trans hw), ih _ (hg w h).2.2 ((hg w h).2.2.trans hw)]
    · rw [vout h, vout (by simp [hn,h] : w ∉ insert z S)]

theorem plug_new {S H g} (hg : Good H S g) {z a b : ℕ} {op : Bool} (ha : a < z) (hb : b < z)
    (hg' : Good H (insert z S) (plug g z (op,a,b))) (x : ℕ → Bool) :
    val (insert z S) (plug g z (op,a,b)) x z = bin op (val S g x a) (val S g x b) := by
  rw [vin hg' (Finset.mem_insert_self ..)]
  simp only [plug, ite_true]
  rw [plug_old hg hg' x a ha, plug_old hg hg' x b hb]

theorem point_full (u v w : ℕ) : point ∅ u v w = true ↔
    w = 0 ∨ w = lport u ∨ w = rport u ∨ w = lport v ∨ w = rport v := by
  simp only [point, decide_eq_true_eq, Finset.notMem_empty]
  tauto

theorem left_full (u v i : ℕ) : point ∅ u v (lport i) = true ↔ i = u ∨ i = v := by
  rw [point_full]
  unfold lport rport
  omega

def moved (H i j w : ℕ) := if w < H then
    if w = lport i ∨ w = rport i then 1 else if w = lport j ∨ w = rport j then H else w
  else w+1

theorem move_lt {H i j w k : ℕ} (_hH : 2 ≤ H) (hk : H ≤ k) (hw : w < k) : moved H i j w < k+1 := by
  unfold moved
  split_ifs <;> omega

theorem extend {n : ℕ} {K S : Finset ℕ} {i j o : ℕ} {g : Gates} (hK : K ⊆ Finset.range n)
    (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) (hg : Good (2*n+2) S g) (hs : Solves (K.erase i) ∅ S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good (2*n+2) T h ∧ Solves K ∅ T h p ∧ T.card ≤ S.card + 3 := by
  classical
  let H := 2*n+2
  have li : lport i < H := by have := Finset.mem_range.mp (hK hi); dsimp [lport,H]; omega
  have lj : lport j < H := by have := Finset.mem_range.mp (hK hj); dsimp [lport,H]; omega
  let m := moved H i j
  let T := insert H (S.image Nat.succ)
  let h : Gates := fun w => if w = H then (false,lport i,lport j) else
    ((g (w-1)).1,m (g (w-1)).2.1,m (g (w-1)).2.2)
  have hp (w : ℕ) (hw : w < H) : w ∉ T := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with e | hh
    · omega
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
    have : H ≤ k := (hg k hk).1
    omega
  have hT : Good H T h := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa [h] using And.intro (le_refl H) (And.intro li lj)
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hkg,ha,hb⟩ := hg k hk
    change H ≤ k at hkg
    have hne : k.succ ≠ H := by omega
    simp only [h, ite_eq_right hne, Nat.succ_sub_one]
    exact ⟨by omega, move_lt (by dsimp [H]; omega) hkg ha, move_lt (by dsimp [H]; omega) hkg hb⟩
  let f (k : ℕ) := if k = i then j else k
  have fm {k : ℕ} (hk : k ∈ K) : f k ∈ K.erase i := by
    by_cases e : k = i <;> simp [f,e,Finset.mem_erase,hij.symm,hj,hk]
  have sim (u v : ℕ) (hu : u ∈ K) (hv : v ∈ K) (w : ℕ) :
      val T h (point ∅ u v) (m w) = val S g (point ∅ (f u) (f v)) w := by
    have un := Finset.mem_range.mp (hK hu)
    have vn := Finset.mem_range.mp (hK hv)
    have fun' := Finset.mem_range.mp (hK (Finset.mem_of_mem_erase (fm hu)))
    have fvn := Finset.mem_range.mp (hK (Finset.mem_of_mem_erase (fm hv)))
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hw : w ∈ S
      · obtain ⟨hkg,ha,hb⟩ := hg w hw
        change H ≤ w at hkg
        have hm : m w = w+1 := by simp [m,moved, Nat.not_lt.mpr hkg]
        have hws : w+1 ∈ T := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
        have hne : w+1 ≠ H := by omega
        rw [hm,vin hT hws,vin hg hw]
        simp only [h,ite_eq_right hne,Nat.add_sub_cancel]
        rw [ih _ ha, ih _ hb]
      · rw [vout hw]
        by_cases hx : w < H
        · by_cases h1 : w = lport i ∨ w = rport i
          · have hm : m w = 1 := by simp [m,moved,hx,h1]
            rw [hm,vout (hp _ (by dsimp [H]; omega)),Bool.eq_iff_iff,point_full,point_full]
            have hfi := (Finset.mem_erase.mp (fm hu)).1
            have hfj := (Finset.mem_erase.mp (fm hv)).1
            unfold lport rport at *
            omega
          · by_cases h2 : w = lport j ∨ w = rport j
            · have hm : m w = H := by simp [m,moved,hx,h1,h2]
              rw [hm,vin hT (Finset.mem_insert_self ..)]
              simp only [h,ite_eq_left rfl,bin,Bool.false_eq_true,ite_false]
              rw [vout (hp _ li),vout (hp _ lj),Bool.eq_iff_iff,Bool.or_eq_true,left_full,left_full,point_full]
              dsimp [f,lport,rport] at *
              split_ifs <;> omega
            · have hm : m w = w := by simp [m,moved,hx,h1,h2]
              rw [hm,vout (hp _ hx),Bool.eq_iff_iff,point_full,point_full]
              unfold f
              split_ifs <;> grind
        · have hm : m w = w+1 := by simp [m,moved,hx]
          have ht : w+1 ∉ T := by
            intro he
            rcases Finset.mem_insert.mp he with he | he
            · omega
            obtain ⟨k,hk,hke⟩ := Finset.mem_image.mp he
            exact hw (Nat.succ.inj hke ▸ hk)
          rw [hm,vout ht,Bool.eq_iff_iff,point_full,point_full]
          dsimp [H,lport,rport] at *
          omega
  let z := max (max (T.sup id) H) (m o) + 1
  have zS : z ∉ T := fun hz => by have hle : z ≤ T.sup id := Finset.le_sup (f := id) hz; dsimp [z] at hle; omega
  have zH : H < z := by dsimp [z]; omega
  have zo : m o < z := by dsimp [z]; omega
  let h1 := plug h z (true,lport i,lport j)
  have hg1 : Good H (insert z T) h1 := plug_good hT zS zH.le (li.trans zH) (lj.trans zH) true
  have z1S : z+1 ∉ insert z T := by
    simp only [Finset.mem_insert,not_or]
    refine ⟨by omega, fun hz => ?_⟩
    have hle : z+1 ≤ T.sup id := Finset.le_sup (f := id) hz
    dsimp [z] at hle
    omega
  let h2 := plug h1 (z+1) (false,z,m o)
  have hg2 : Good H (insert (z+1) (insert z T)) h2 := plug_good hg1 z1S (by omega) (by omega) (by omega) false
  refine ⟨_,h2,z+1,hg2,?_,?_⟩
  · intro u hu v hv
    rw [plug_new hg1 (by omega) (by omega) hg2, plug_new hT (li.trans zH) (lj.trans zH) hg1,
      vout (hp _ li),vout (hp _ lj),plug_old hT hg1 _ _ zo,sim u v hu hv,hs _ (fm hu) _ (fm hv)]
    rw [Bool.eq_iff_iff]
    simp only [bin,ite_true,Bool.false_eq_true,ite_false,Bool.or_eq_true,Bool.and_eq_true,left_full,decide_eq_true_eq]
    dsimp [f]
    split_ifs <;> omega
  · have ht := Finset.card_insert_le H (S.image Nat.succ)
    have ht' := Finset.card_image_le (s := S) (f := Nat.succ)
    rw [Finset.card_insert_of_notMem z1S, Finset.card_insert_of_notMem zS]
    change (insert H (S.image Nat.succ)).card + 1 + 1 ≤ _
    omega

theorem frontier {H S g} (hg : Good H S g) (k : ℕ) (T : Finset ℕ) (hT : ∀ w ∈ T, w ∈ S → w < k) :
    ∃ U : Finset ℕ, U.card ≤ T.card + ((Finset.range k).filter (· ∈ S)).card ∧
      ∀ x y : ℕ → Bool, (∀ w ∈ U, x w = true → y w = true) →
        ∀ w ∈ T, val S g x w = true → val S g y w = true := by
  classical
  induction k generalizing T with
  | zero =>
    refine ⟨T,by simp,?_⟩
    intro x y hxy w hw
    have hn : w ∉ S := fun e => Nat.not_lt_zero _ (hT w hw e)
    simpa only [vout hn] using hxy w hw
  | succ k ih =>
    have step : ((Finset.range k).filter (· ∈ S)).card ≤ ((Finset.range (k+1)).filter (· ∈ S)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    by_cases h : k ∈ T ∧ k ∈ S
    · obtain ⟨hkt,hks⟩ := h
      let a := (g k).2.1
      let b := (g k).2.2
      let T' := insert a (insert b (T.erase k))
      have ha : a < k := (hg k hks).2.1
      have hb : b < k := (hg k hks).2.2
      obtain ⟨U,hU,hs⟩ := ih T' (by
        intro w hw hwS
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ha
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hb
        have h' := Finset.mem_erase.mp hw
        have := hT w h'.2 hwS
        omega)
      refine ⟨U,?_,?_⟩
      · have c1 := Finset.card_insert_le a (insert b (T.erase k))
        have c2 := Finset.card_insert_le b (T.erase k)
        have c3 := Finset.card_erase_add_one hkt
        change U.card ≤ (insert a (insert b (T.erase k))).card + _ at hU
        rw [Finset.range_add_one,Finset.filter_insert]
        have eh : k ∉ (Finset.range k).filter (· ∈ S) := by simp
        rw [ite_eq_left hks,Finset.card_insert_of_notMem eh]
        omega
      · intro x y hxy w hw
        by_cases he : w = k
        · subst w
          rw [vin hg hks,vin hg hks]
          exact bin_mono (hs x y hxy a (Finset.mem_insert_self ..))
            (hs x y hxy b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
        · exact hs x y hxy w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hw⟩)))
    · obtain ⟨U,hU,hs⟩ := ih T (by
        intro w hw hws
        have := hT w hw hws
        have hne : w ≠ k := fun e => h ⟨e ▸ hw, e ▸ hws⟩
        omega)
      exact ⟨U,by omega,hs⟩

theorem input_bound {H : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ} (hk : 2 ≤ K.card)
    (hm : M ⊆ K) (hg : Good H S g) (hs : Solves K M S g o) :
    K.card + M.card ≤ S.card + 1 := by
  classical
  obtain ⟨U,hu,hsup⟩ := frontier hg (o+1) {o} (by simp)
  have cc : U.card ≤ S.card+1 := by
    have : ((Finset.range (o+1)).filter (· ∈ S)).card ≤ S.card :=
      Finset.card_le_card fun k h => (Finset.mem_filter.mp h).2
    simp only [Finset.card_singleton] at hu
    omega
  have wit (i j : ℕ) (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j) :
      (∃ w ∈ U, w = lport i ∨ (i ∉ M ∧ w = rport i)) ∧
      (∃ w ∈ U, w = rport i ∨ (i ∉ M ∧ w = lport i)) := by
    have left_bad (a b : ℕ) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
        ∃ w ∈ U, point M a b w = true ∧ point M j j w = false := by
      by_contra! hn
      have ff := hsup (point M a b) (point M j j) (by
        intro w hw ht
        simpa using hn w hw ht) o (Finset.mem_singleton_self o) (by rw [hs a ha b hb]; simp [hab])
      simp [hs j hj j hj] at ff
    constructor
    · obtain ⟨w,hw,h1,h2⟩ := left_bad i j hi hj hne
      refine ⟨w,hw,?_⟩
      simp [point] at h1 h2
      tauto
    · obtain ⟨w,hw,h1,h2⟩ := left_bad j i hj hi hne.symm
      refine ⟨w,hw,?_⟩
      simp [point] at h1 h2
      tauto
  let f (i : ℕ) := if lport i ∈ U then lport i else rport i
  have grab (i : ℕ) (hi : i ∈ K) : f i ∈ U ∧ (i ∈ M → lport i ∈ U ∧ rport i ∈ U) := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (K.erase i).card by have := Finset.card_erase_add_one hi; omega)
    obtain ⟨h1,h2⟩ := wit i j hi (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
    obtain ⟨a,ha,ha'⟩ := h1
    obtain ⟨b,hb,hb'⟩ := h2
    dsimp only [f]
    split_ifs <;> grind
  have fits : K.image f ∪ M.image rport ⊆ U := by
    intro w hw
    rcases Finset.mem_union.mp hw with hl | hr
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      exact (grab i hi).1
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
      exact ((grab i (hm hi)).2 hi).2
  have dis : Disjoint (K.image f) (M.image rport) := by
    rw [Finset.disjoint_left]
    rintro _ hw hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hl
    have hj' := ((grab j (hm hj)).2 hj).1
    dsimp only [f] at he
    split_ifs at he with h
    · unfold lport rport at he
      omega
    · have : j = i := by unfold rport at he; omega
      subst j
      exact h hj'
  have inj : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    split_ifs at he <;> unfold lport rport at * <;> omega
  have inj' : Function.Injective rport := by intro i j he; unfold rport at he; omega
  have ct := Finset.card_le_card fits
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj'] at ct
  omega

theorem base_two {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ}
    (hK : K ⊆ Finset.range n) (hm : M ⊆ K) (hk : K.card = 2)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good (2*n+2) T h ∧ Solves K ∅ T h p ∧ T.card + M.card ≤ S.card := by
  have cb := input_bound (by omega : 2 ≤ K.card) hm hg hs
  obtain ⟨i,j,hij,hpair⟩ := Finset.card_eq_two.mp hk
  have hi : i < n := Finset.mem_range.mp (hK (by simp [hpair]))
  have hj : j < n := Finset.mem_range.mp (hK (by simp [hpair]))
  let H := 2*n+2
  let h : Gates := fun _ => (true,lport i,lport j)
  have li : lport i < H := by dsimp [lport,H]; omega
  have lj : lport j < H := by dsimp [lport,H]; omega
  have hgood : Good H {H} h := by
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact ⟨le_rfl,li,lj⟩
  refine ⟨{H},h,H,hgood,?_,by simp only [Finset.card_singleton]; omega⟩
  intro u hu v hv
  rw [vin hgood (Finset.mem_singleton_self H)]
  change bin true (val {H} h _ (lport i)) (val {H} h _ (lport j)) = _
  rw [vout (by simpa using li.ne : lport i ∉ ({H} : Finset ℕ)), vout (by simpa using lj.ne : lport j ∉ ({H} : Finset ℕ)),Bool.eq_iff_iff]
  simp only [bin,ite_true,Bool.and_eq_true,left_full,decide_eq_true_eq]
  simp only [hpair,Finset.mem_insert,Finset.mem_singleton] at hu hv
  omega

theorem discount {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ}
    (hK : K ⊆ Finset.range n) (hm : M ⊆ K) (hk : 2 ≤ K.card)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good (2*n+2) T h ∧ Solves K ∅ T h p ∧ T.card + M.card ≤ S.card := by
  classical
  generalize hc : M.card = c
  induction c using Nat.strong_induction_on generalizing K M S g o with
  | ind c ih =>
    by_cases h0 : M = ∅
    · subst M
      exact ⟨S,g,o,hg,hs,by simp [← hc]⟩
    by_cases hk2 : K.card = 2
    · simpa only [← hc] using base_two hK hm hk2 hg hs
    have hk3 : 3 ≤ K.card := by omega
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have cm := Finset.card_erase_add_one hi
    have ck := Finset.card_erase_add_one (hm hi)
    have clt : (M.erase i).card < c := by omega
    obtain ⟨N,d,q,hd,hq,hn,cs⟩ := nrNormalize hg hs
    rcases crStep hK hm hi hk3 hd hq hn with ⟨w,hw,ha⟩ | ⟨F,hF,cf,ha⟩
    · have hf : {w} ⊆ N := Finset.singleton_subset_iff.mpr hw
      obtain ⟨d',q',hd',hq'⟩ := prune hd (merge_solves hd hq i) hf (by simpa using ha)
      obtain ⟨T,h,p,ht,hp,ct⟩ := ih _ clt hK ((Finset.erase_subset i M).trans hm) hk hd' hq' rfl
      have ce := Finset.card_sdiff_add_card_eq_card hf
      simp only [Finset.card_singleton] at ce
      exact ⟨T,h,p,ht,hp,by omega⟩
    · obtain ⟨d',q',hd',hq'⟩ := prune hd (delete_solves hd hq i) hF ha
      have hkm : K.erase i ⊆ Finset.range n := (Finset.erase_subset i K).trans hK
      have hmm : M.erase i ⊆ K.erase i := Finset.erase_subset_erase i hm
      obtain ⟨T,h,p,ht,hp,ct⟩ := ih _ clt hkm hmm (by omega) hd' hq' rfl
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (K.erase i).card by omega)
      obtain ⟨T',h',p',ht',hp',ct'⟩ := extend hK (hm hi) (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm ht hp
      have ce := Finset.card_sdiff_add_card_eq_card hF
      exact ⟨T',h',p',ht',hp',by omega⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ioRun (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem ioSnoc (gs : List Gate) (g : Gate) (x : List Bool) :
    ioRun (gs ++ [g]) x = ioRun gs x ++ [g.op.eval (g.inputs.map fun i => (ioRun gs x).getD i false)] := by
  simp [ioRun, List.foldl_append]

theorem ioLen (gs : List Gate) (x : List Bool) : (ioRun gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [ioRun]
  | append_singleton gs g ih => rw [ioSnoc]; simp [ih]; omega

theorem ioGet (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem ioLast (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem ioPrefix (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (ioRun (gs ++ hs) x).getD i false = (ioRun gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, ioSnoc, ioGet _ _ _ (by rw [ioLen, List.length_append]; omega), ih]

theorem ioInput (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (ioRun gs x).getD i false = x.getD i false := by
  simpa [ioRun] using ioPrefix [] gs x i (by simpa using hi)

theorem ioGate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (ioRun gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (ioRun gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen := ioLen gs x
    have same (k : ℕ) (hk : k ≤ gs.length) (l : List ℕ) :
        (l.map fun i => if i < x.length + k then (ioRun (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (ioRun gs x).getD i false else false := by
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact ioPrefix gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), ioPrefix gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, ioSnoc, ← hlen, ioLast]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)

def ioWire (n j i : ℕ) := if i < n then lport i else if i < 2*n then rport (i-n)
  else if i < 2*n+j then i+2 else 1

theorem ioWireLt (n j i : ℕ) : ioWire n j i < 2*n+2+j := by
  unfold ioWire lport rport; split_ifs <;> omega

def ioArg (n j k : ℕ) (b : Bool) (l : List ℕ) :=
  (l[k]?.map (ioWire n j)).getD (if b then 0 else 1)

theorem ioArgLt (n j k : ℕ) (b : Bool) (l : List ℕ) : ioArg n j k b l < 2*n+2+j := by
  unfold ioArg
  cases l[k]? with
  | none => cases b <;> simp; omega
  | some i => exact ioWireLt n j i

def ioPairGate (n j : ℕ) (q : Gate) : Bool × ℕ × ℕ :=
  let b := match q.op with | .and => true | _ => false
  (b, ioArg n j 0 b q.inputs, ioArg n j 1 b q.inputs)

theorem ioPairEval (n j : ℕ) (q : Gate) (V R : ℕ → Bool) (h0 : V 0 = true) (h1 : V 1 = false)
    (hv : ∀ i, V (ioWire n j i) = R i) (hop : q.op = GateOp.and ∨ q.op = GateOp.or)
    (hq : q.inputs.length ≤ 2) :
    bin (ioPairGate n j q).1 (V (ioPairGate n j q).2.1) (V (ioPairGate n j q).2.2) = q.op.eval (q.inputs.map R) := by
  rcases q with ⟨op,l⟩
  change op = _ ∨ op = _ at hop
  change l.length ≤ 2 at hq
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩ <;> rcases hop with rfl | rfl <;>
    simp_all [ioPairGate, ioArg, bin, GateOp.eval]

theorem ioFrom {n s : ℕ} (hn : 2 ≤ n)
    (hr : RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s) :
    ∃ S : Finset ℕ, ∃ g : Gates, ∃ o : ℕ, Good (2*n+2) S g ∧
      Solves (Finset.range n) (Finset.range n) S g o ∧ S.card ≤ s := by
  obtain ⟨C, hC, hc, hrep⟩ := hr
  let H := 2*n+2
  let S := Finset.Ico H (H + C.gates.length)
  let g : Gates := fun w => if h : w-H < C.gates.length then ioPairGate n (w-H) C.gates[w-H] else (false,0,0)
  have good : Good H S g := by
    intro w hw
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hw
    have hj : w-H < C.gates.length := by omega
    simp only [g, dite_eq_left hj, ioPairGate]
    have h : 2*n+2+(w-H) = w := by dsimp [H] at ha ⊢; omega
    exact ⟨ha, (ioArgLt _ _ _ _ _).trans_le h.le, (ioArgLt _ _ _ _ _).trans_le h.le⟩
  refine ⟨S, g, ioWire n C.gates.length C.output, good, ?_, by simpa [S, Circuit.size] using hc⟩
  intro u hu v hv
  have hu' := Finset.mem_range.mp hu
  have hv' := Finset.mem_range.mp hv
  let U : Fin n := ⟨u,hu'⟩
  let V : Fin n := ⟨v,hv'⟩
  let x := oneEach U V
  let p := point (Finset.range n) u v
  have px (w : ℕ) : p w = decide (w = 0 ∨ w = lport u ∨ w = rport v) := by simp [p,point,hu,hv]
  have xl : x.length = 2*n := by simp [x,oneEach]; omega
  have lower (w : ℕ) (hw : w < H) : val S g p w = p w := vout (by simp [S, not_le.mpr hw])
  have h0 : val S g p 0 = true := by rw [lower 0 (by dsimp [H]; omega),px]; simp
  have h1 : val S g p 1 = false := by rw [lower 1 (by dsimp [H]; omega),px]; simp [lport,rport]
  have simw : ∀ w, val S g p (ioWire n C.gates.length w) = (ioRun C.gates x).getD w false := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hin : w < 2*n
      · have hwin : w < x.length := by omega
        rw [ioInput C.gates x w hwin]
        simp only [x,oneEach] at hwin ⊢
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwin]
        simp only [Option.getD_some]
        by_cases hl : w < n
        · rw [ioWire, ite_eq_left hl, lower _ (by dsimp [H,lport]; omega), px]
          have hw' : w < (List.ofFn fun i : Fin n => decide (i=U)).length := by simpa using hl
          rw [List.getElem_append_left hw']
          simp only [List.getElem_ofFn]
          rw [decide_eq_decide]
          simp only [lport,rport,Fin.ext_iff,U]
          omega
        · rw [ioWire, ite_eq_right hl, ite_eq_left hin, lower _ (by dsimp [H,rport]; omega), px]
          have hw' : ¬ w < (List.ofFn fun i : Fin n => decide (i=U)).length := by simpa using hl
          rw [List.getElem_append_right (Nat.le_of_not_gt hw')]
          simp only [List.getElem_ofFn]
          rw [decide_eq_decide]
          simp only [List.length_ofFn,lport,rport,Fin.ext_iff,V]
          omega
      · by_cases hw : w < 2*n+C.gates.length
        · let j := w-2*n
          have hj : j < C.gates.length := by dsimp [j]; omega
          have hwj : 2*n+j = w := by dsimp [j]; omega
          have hsub : w+2-H = j := by dsimp [H,j]; omega
          have hgp : g (w+2) = ioPairGate n j C.gates[j] := by simp [g,hsub,hj]
          have hwm : w+2 ∈ S := by simp [S,H]; omega
          rw [ioWire, ite_eq_right (by omega), ite_eq_right hin, ite_eq_left hw, vin good hwm, hgp]
          have hg := ioGate C.gates x j hj
          rw [xl, hwj] at hg
          rw [hg]
          apply ioPairEval _ _ _ _ _ h0 h1 _ (by simpa using (hC _ (List.getElem_mem hj)).1) (hC _ (List.getElem_mem hj)).2
          intro i
          split_ifs with h
          · rw [← ih i h]; congr 1; unfold ioWire; split_ifs <;> omega
          · have e : ioWire n j i = 1 := by unfold ioWire; split_ifs <;> omega
            rw [e,h1]
        · rw [ioWire, ite_eq_right (by omega), ite_eq_right hin, ite_eq_right hw, h1,
            List.getD_eq_default _ _ (by rw [ioLen,xl]; omega)]
  rw [simw]
  change C.eval (oneEach U V) = _
  simpa [U,V,Fin.ext_iff] using hrep U V

def ioRv (x : List Bool) : Bool ⊕ ℕ → Bool
  | .inl b => b
  | .inr i => x.getD i false

def ioSeed (n w : ℕ) : Bool ⊕ ℕ :=
  if w = 0 then .inl true else if 2 ≤ w ∧ (w-2)/2 < n then .inr ((w-2)/2) else .inl false

def ioBits {n : ℕ} (x : Fin n → Bool) (w : ℕ) := ioRv (List.ofFn x) (ioSeed n w)

def ioOK (q : Gate) := (q.op = GateOp.and ∨ q.op = GateOp.or) ∧ q.inputs.length ≤ 2

theorem ioEmit (n : ℕ) (hs : List Gate) (op : Bool) (a b : Bool ⊕ ℕ) :
    ∃ (e : List Gate) (r : Bool ⊕ ℕ), (∀ q ∈ e, ioOK q) ∧ e.length ≤ 1 ∧
      ((∀ t, a = .inr t → t < n+hs.length) → (∀ t, b = .inr t → t < n+hs.length) →
        ∀ t, r = .inr t → t < n+hs.length+e.length) ∧
      ∀ x : Fin n → Bool, ioRv (ioRun (hs++e) (List.ofFn x)) r =
        bin op (ioRv (ioRun hs (List.ofFn x)) a) (ioRv (ioRun hs (List.ofFn x)) b) := by
  rcases a with c | i
  · refine ⟨[], if c = op then b else .inl c, by simp, by simp, ?_, ?_⟩
    · cases op <;> cases c <;> simp
    · cases op <;> cases c <;> simp [ioRv,bin]
  · rcases b with d | j
    · refine ⟨[], if d = op then .inr i else .inl d, by simp, by simp, ?_, ?_⟩
      · cases op <;> cases d <;> simp
      · cases op <;> cases d <;> simp [ioRv,bin]
    · let q : Gate := ⟨if op then GateOp.and else GateOp.or, [i,j]⟩
      refine ⟨[q], .inr (n+hs.length), by cases op <;> simp [q,ioOK], by simp, by simp, ?_⟩
      intro x
      have hl : (ioRun hs (List.ofFn x)).length = n+hs.length := by simp [ioLen]
      simp only [ioRv]
      rw [ioSnoc, ← hl, ioLast]
      cases op <;> simp [q,bin,GateOp.eval]

theorem ioCompile {n H : ℕ} {S : Finset ℕ} {g : Gates} (hg : Good H S g) (k : ℕ) :
    ∃ (hs : List Gate) (m : ℕ → Bool ⊕ ℕ), (∀ q ∈ hs, ioOK q) ∧
      hs.length ≤ (S.filter (· < k)).card ∧
      (∀ w < k, ∀ t, m w = .inr t → t < n+hs.length) ∧
      ∀ w < k, ∀ x : Fin n → Bool, ioRv (ioRun hs (List.ofFn x)) (m w) = val S g (ioBits x) w := by
  induction k with
  | zero => exact ⟨[], fun _ => .inl false, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨hs,m,hok,hlen,hb,he⟩ := ih
    have step : ∃ (e : List Gate) (r : Bool ⊕ ℕ), (∀ q ∈ e, ioOK q) ∧
        hs.length+e.length ≤ (S.filter (· < k+1)).card ∧
        (∀ t, r = .inr t → t < n+hs.length+e.length) ∧
        ∀ x : Fin n → Bool, ioRv (ioRun (hs++e) (List.ofFn x)) r = val S g (ioBits x) k := by
      by_cases hk : k ∈ S
      · have ha := (hg k hk).2
        obtain ⟨e,r,h1,h2,h3,h4⟩ := ioEmit n hs (g k).1 (m (g k).2.1) (m (g k).2.2)
        have hf : S.filter (· < k+1) = insert k (S.filter (· < k)) := by
          ext i
          by_cases heq : i = k
          · subst i; simp [hk]
          · simp only [Finset.mem_filter, Finset.mem_insert, heq, false_or]
            rw [show i < k+1 ↔ i < k by omega]
        refine ⟨e,r,h1,?_, h3 (hb _ ha.1) (hb _ ha.2), ?_⟩
        · rw [hf,Finset.card_insert_of_notMem (by simp)]; omega
        · intro x; rw [h4,he _ ha.1,he _ ha.2,vin hg hk]
      · refine ⟨[], ioSeed n k, by simp, ?_, ?_, ?_⟩
        · simp only [List.length_nil,Nat.add_zero]
          apply hlen.trans (Finset.card_le_card ?_)
          intro i hi
          obtain ⟨him,hik⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨him, by omega⟩
        · intro t ht
          unfold ioSeed at ht
          split_ifs at ht with h z
          cases ht; simp; omega
        · intro x
          rw [List.append_nil,vout hk]
          unfold ioBits ioSeed
          split_ifs with h z
          · rfl
          · exact ioInput _ _ _ (by simpa using z.2)
          · rfl
    obtain ⟨e,r,hq,hl,hr,hev⟩ := step
    refine ⟨hs++e,Function.update m k r,fun q h => (List.mem_append.mp h).elim (hok q) (hq q),
      by simpa using hl, ?_, ?_⟩
    · intro w hw t ht
      by_cases h : w = k
      · subst w; simpa [Function.update_self,List.length_append,Nat.add_assoc] using hr t (by simpa using ht)
      · rw [Function.update_of_ne h] at ht
        have := hb w (by omega) t ht
        rw [List.length_append]; omega
    · intro w hw x
      by_cases h : w = k
      · subst w; simpa using hev x
      · rw [Function.update_of_ne h, ← he w (by omega) x]
        cases hmw : m w with
        | inl b => rfl
        | inr t => exact ioPrefix _ _ _ _ (by simpa using hb w (by omega) t hmw)

theorem ioMonobin {a b c d : Bool} (op : Bool) (h1 : a ≤ c) (h2 : b ≤ d) :
    bin op a b ≤ bin op c d := by
  cases op <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bin]

theorem ioMono {H : ℕ} {S : Finset ℕ} {g : Gates} (hg : Good H S g) {a b : ℕ → Bool}
    (h : ∀ i, a i ≤ b i) (w : ℕ) : val S g a w ≤ val S g b w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ S
    · rw [vin hg hw,vin hg hw]
      exact ioMonobin _ (ih _ (hg _ hw).2.1) (ih _ (hg _ hw).2.2)
    · simpa [vout hw] using h w

def ioPt {n : ℕ} (a b i : Fin n) := decide (i=a ∨ i=b)

theorem ioPairBits {n : ℕ} (a b : Fin n) : ioBits (ioPt a b) = point ∅ a b := by
  funext w
  unfold ioBits ioSeed
  split_ifs with h h
  · simp [ioRv,point,h]
  · have hi : (w-2)/2 < (List.ofFn (ioPt a b)).length := by simpa using h.2
    simp only [ioRv,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
      List.getElem_ofFn,ioPt,Fin.ext_iff,point,Finset.notMem_empty,not_false_eq_true,true_and,decide_eq_decide,lport,rport]
    omega
  · simp only [ioRv,point,lport,rport,Finset.notMem_empty,not_false_eq_true,true_and]
    symm
    apply decide_eq_false
    have := a.isLt; have := b.isLt; omega

theorem ioBitsMono {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) (w : ℕ) : ioBits x w ≤ ioBits y w := by
  unfold ioBits ioSeed
  split_ifs with h0 hi
  · exact le_rfl
  · have h₁ : (w-2)/2 < (List.ofFn x).length := by simpa using hi.2
    have h₂ : (w-2)/2 < (List.ofFn y).length := by simpa using hi.2
    simpa only [ioRv,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,
      Option.getD_some,List.getElem_ofFn] using h ⟨(w-2)/2,hi.2⟩
  · exact le_rfl

theorem ioTo {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good (2*n+2) S g) (hs : Solves (Finset.range n) ∅ S g o) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ S.card ∧
      (∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true) ∧
      (∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) := by
  classical
  have pair (a b : Fin n) : val S g (ioBits (ioPt a b)) o = decide (a ≠ b) := by
    rw [ioPairBits]
    simpa [Fin.ext_iff] using hs a (Finset.mem_range.mpr a.isLt) b (Finset.mem_range.mpr b.isLt)
  obtain ⟨qs,m,hok,hlen,_,he⟩ := ioCompile (n:=n) hg (o+1)
  have ev := he o (by omega)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  cases hm : m o with
  | inl c =>
    have v0 := ev (ioPt a a)
    have v1 := ev (ioPt a b)
    simp [hm,ioRv,pair,ab] at v0 v1
    simp_all
  | inr t =>
    let C : Circuit := ⟨qs,t⟩
    have hval (x : Fin n → Bool) : C.eval (List.ofFn x) = val S g (ioBits x) o := by
      simpa [hm,ioRv,C,Circuit.eval,Circuit.wires,ioRun] using ev x
    refine ⟨C,fun q hq => ⟨by simpa using (hok q hq).1,(hok q hq).2⟩,
      hlen.trans (Finset.card_le_card (Finset.filter_subset _ _)), ?_, ?_⟩
    · intro x hx
      rw [List.count_ofFn] at hx
      obtain ⟨i,j,hij,heq⟩ := Finset.card_eq_two.mp hx
      have ex : x = ioPt i j := by
        funext k
        have hk := Finset.ext_iff.mp heq k
        simp at hk
        cases hb : x k <;> simp_all [ioPt]
      rw [ex,hval,pair]; simp [hij]
    · intro x hx
      rw [List.count_ofFn] at hx
      let _ : Nonempty (Fin n) := ⟨a⟩
      obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hx
      have bound (j : Fin n) : x j ≤ ioPt i i j := by
        cases hj : x j
        · simp
        · have eq : j = i := by simpa using hi (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)
          simp [ioPt,eq]
      have h := ioMono hg (ioBitsMono bound) o
      rw [pair] at h
      rw [hval]
      exact le_antisymm (by simpa using h) (Bool.false_le _)

theorem crown_to_threshold : ∀ n s : ℕ, 2 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size + n ≤ s ∧ (∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true) ∧ (∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) := by
  intro n s hn hr
  obtain ⟨S,g,o,hg,hs,cs⟩ := PEqualNP.Outside.L_meta_18830_not.LibraryCrown.ioFrom hn hr
  obtain ⟨T,h,p,ht,hp,ct⟩ := PEqualNP.Outside.L_meta_18830_not.LibraryCrown.discount (n := n)
    (K := Finset.range n) (M := Finset.range n) (fun _ h => h) (fun _ h => h) (by simpa using hn) hg hs
  obtain ⟨C,hC,hsize,hpos,hneg⟩ := PEqualNP.Outside.L_meta_18830_not.LibraryCrown.ioTo hn ht hp
  simp only [Finset.card_range] at ct
  exact ⟨C,hC,by omega,hpos,hneg⟩

end PEqualNP.Outside.L_meta_18830_not.LibraryCrown

namespace PEqualNP.Outside.L_meta_18830_not.LibrarySix

namespace Crown9304
def two (z : Fin 6 → Bool) := ∃ i j : Fin 6, i≠j ∧ z i=true ∧ z j=true
instance (z : Fin 6 → Bool) : Decidable (two z) := by unfold two; infer_instance
end Crown9304

namespace ThresholdFive

def zeroGate (k : Fin 4) (a b : Bool) : Bool :=
  match k.val with
  | 0 => a && b
  | 1 => a || b
  | 2 => a && !b
  | _ => !a && b

theorem zeroGate_canalizes :
    ∀ k : Fin 4,
      (∃ b c : Bool, ∀ a : Bool, zeroGate k a b = c) ∧
      (∃ a c : Bool, ∀ b : Bool, zeroGate k a b = c) := by
  decide

abbrev Formula (n : Nat) := BinaryTree (Sum (Fin n) Bool)

def formEval {n : Nat} : Formula n → (Fin n → Bool) → Bool
  | .nil, _ => false
  | .node (.inl i) _ _, x => x i
  | .node (.inr false) l r, x => formEval l x || formEval r x
  | .node (.inr true) l r, x => formEval l x && formEval r x

def singleInput {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

def pairInput {n : Nat} (i j : Fin n) : Fin n → Bool :=
  fun k => decide (k = i ∨ k = j)

def formOcc {n : Nat} : Formula n → Fin n → Nat
  | .nil, _ => 0
  | .node (.inl j) _ _, i => if j = i then 1 else 0
  | .node (.inr _) l r, i => formOcc l i + formOcc r i

def formCut {n : Nat} (l r : Formula n) (i : Fin n) : Option Bool :=
  match formEval l (singleInput i), formEval r (singleInput i) with
  | true, false => some false
  | false, true => some true
  | _, _ => none

def formCuts {n : Nat} : Formula n → List (Fin n → Option Bool)
  | .nil => []
  | .node (.inl _) _ _ => []
  | .node (.inr false) l r => formCuts l ++ formCuts r
  | .node (.inr true) l r => formCut l r :: (formCuts l ++ formCuts r)

def formDegree {n : Nat} (t : Formula n) (i : Fin n) : Nat :=
  (formCuts t).countP fun c => (c i).isSome

theorem form_charge {n : Nat} (t : Formula n) (i : Fin n) :
    formDegree t i + (formEval t (singleInput i)).toNat ≤ formOcc t i := by
  induction t with
  | nil => simp [formDegree, formCuts, formEval, formOcc]
  | node a l r hl hr =>
    cases a with
    | inl j =>
      by_cases h : j = i <;>
        simp [formDegree, formCuts, formEval, formOcc, singleInput, h]
    | inr op =>
      cases op <;>
        cases el : formEval l (singleInput i) <;>
        cases er : formEval r (singleInput i) <;>
        simp [formDegree, formCuts, formEval, formOcc, formCut, el, er,
          List.countP_append] at * <;> omega

theorem form_pair_separator {n : Nat} (t : Formula n) (i j : Fin n)
    (hp : formEval t (pairInput i j) = true)
    (hi : formEval t (singleInput i) = false)
    (hj : formEval t (singleInput j) = false) :
    ∃ c ∈ formCuts t,
      (c i = some false ∧ c j = some true) ∨
      (c i = some true ∧ c j = some false) := by
  induction t with
  | nil => simp [formEval] at hp
  | node a l r hl hr =>
    cases a with
    | inl k =>
      simp [formEval, pairInput] at hp
      simp [formEval, singleInput] at hi hj
      rcases hp with hp | hp
      · exact (hi hp).elim
      · exact (hj hp).elim
    | inr op =>
      cases op with
      | false =>
        simp only [formEval, Bool.or_eq_true] at hp
        simp only [formEval, Bool.or_eq_false_iff] at hi hj
        rcases hp with hp | hp
        · obtain ⟨c, hc, hs⟩ := hl hp hi.1 hj.1
          exact ⟨c, by simp [formCuts, hc], hs⟩
        · obtain ⟨c, hc, hs⟩ := hr hp hi.2 hj.2
          exact ⟨c, by simp [formCuts, hc], hs⟩
      | true =>
        simp only [formEval, Bool.and_eq_true] at hp
        have liftL (hli : formEval l (singleInput i) = false)
            (hlj : formEval l (singleInput j) = false) :
            ∃ c ∈ formCuts (.node (.inr true) l r),
              (c i = some false ∧ c j = some true) ∨
              (c i = some true ∧ c j = some false) := by
          obtain ⟨c, hc, hs⟩ := hl hp.1 hli hlj
          exact ⟨c, by simp [formCuts, hc], hs⟩
        have liftR (hri : formEval r (singleInput i) = false)
            (hrj : formEval r (singleInput j) = false) :
            ∃ c ∈ formCuts (.node (.inr true) l r),
              (c i = some false ∧ c j = some true) ∨
              (c i = some true ∧ c j = some false) := by
          obtain ⟨c, hc, hs⟩ := hr hp.2 hri hrj
          exact ⟨c, by simp [formCuts, hc], hs⟩
        cases eli : formEval l (singleInput i) with
        | false =>
          cases elj : formEval l (singleInput j) with
          | false => exact liftL eli elj
          | true =>
            have erj : formEval r (singleInput j) = false := by
              simpa [formEval, elj] using hj
            cases eri : formEval r (singleInput i) with
            | false => exact liftR eri erj
            | true =>
              refine ⟨formCut l r, by simp [formCuts], Or.inr ?_⟩
              simp [formCut, eli, elj, eri, erj]
        | true =>
          have eri : formEval r (singleInput i) = false := by
            simpa [formEval, eli] using hi
          cases erj : formEval r (singleInput j) with
          | false => exact liftR eri erj
          | true =>
            have elj : formEval l (singleInput j) = false := by
              simpa [formEval, erj] using hj
            refine ⟨formCut l r, by simp [formCuts], Or.inl ?_⟩
            simp [formCut, eli, elj, eri, erj]

open scoped BigOperators

def cCube {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : α → Bool) : Finset (α → Bool) :=
  Fintype.piFinset fun a => if a ∈ s then {b a} else Finset.univ

theorem cCubeMember {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b f : α → Bool) :
    f ∈ cCube s b ↔ ∀ a ∈ s, f a = b a := by
  simp only [cCube, Fintype.mem_piFinset]
  constructor
  · intro h a ha
    simpa only [ite_eq_left ha, Finset.mem_singleton] using h a
  · intro h a
    by_cases ha : a ∈ s
    · simpa only [ite_eq_left ha, Finset.mem_singleton] using h a ha
    · simp only [ite_eq_right ha, Finset.mem_univ]

theorem cCubeCard {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : α → Bool) :
    (cCube s b).card = ∏ a : α, if a ∈ s then 1 else 2 := by
  rw [cCube, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro a ha
  by_cases hs : a ∈ s <;> simp [hs]

theorem cCubeVolume {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : α → Bool) :
    (cCube s b).card * 2 ^ s.card = 2 ^ Fintype.card α := by
  rw [cCubeCard]
  have hs : (∏ a : α, if a ∈ s then 2 else 1) = 2 ^ s.card := by simp
  rw [← hs, ← Finset.prod_mul_distrib]
  have he : (∏ a : α, (if a ∈ s then 1 else 2) * (if a ∈ s then 2 else 1)) =
      ∏ _a : α, 2 := by
    apply Finset.prod_congr rfl
    intro a ha
    by_cases h : a ∈ s <;> simp [h]
  rw [he]
  simp

theorem cCubeQuarter {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : α → Bool) (hs : s.card ≤ 2) :
    2 ^ Fintype.card α ≤ (cCube s b).card * 4 := by
  have hpow : 2 ^ s.card ≤ 4 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs
  calc
    2 ^ Fintype.card α = (cCube s b).card * 2 ^ s.card := (cCubeVolume s b).symm
    _ ≤ (cCube s b).card * 4 := Nat.mul_le_mul_left _ hpow

theorem cFiveSeparatedImpossible {α : Type*} [Fintype α] [DecidableEq α]
    (s : Fin 5 → Finset α) (b : Fin 5 → α → Bool)
    (small : ∀ i, (s i).card ≤ 2)
    (separates : ∀ i j, i ≠ j → ∃ a, a ∈ s i ∧ a ∈ s j ∧ b i a ≠ b j a) :
    False := by
  classical
  have hd : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
      (fun i => cCube (s i) (b i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro f hfi hfj
    obtain ⟨a, hai, haj, hab⟩ := separates i j hij
    have hia := (cCubeMember (s i) (b i) f).mp hfi a hai
    have hja := (cCubeMember (s j) (b j) f).mp hfj a haj
    exact hab (hia.symm.trans hja)
  have upper : (∑ i : Fin 5, (cCube (s i) (b i)).card) ≤ 2 ^ Fintype.card α := by
    rw [← Finset.card_biUnion hd]
    have h := Finset.card_le_univ
      ((Finset.univ : Finset (Fin 5)).biUnion fun i => cCube (s i) (b i))
    simpa using h
  have lower : 5 * 2 ^ Fintype.card α ≤
      (∑ i : Fin 5, (cCube (s i) (b i)).card) * 4 := by
    calc
      5 * 2 ^ Fintype.card α = ∑ _i : Fin 5, 2 ^ Fintype.card α := by simp
      _ ≤ ∑ i : Fin 5, (cCube (s i) (b i)).card * 4 := by
        apply Finset.sum_le_sum
        intro i hi
        exact cCubeQuarter (s i) (b i) (small i)
      _ = (∑ i : Fin 5, (cCube (s i) (b i)).card) * 4 :=
        (Finset.sum_mul _ _ _).symm
  have hp : 0 < 2 ^ Fintype.card α := Nat.pow_pos (by decide)
  omega

theorem no_readtwice_five (t : Formula 5)
    (hocc : ∀ i, formOcc t i ≤ 2)
    (hs : ∀ i, formEval t (singleInput i) = false)
    (hp : ∀ i j, i ≠ j → formEval t (pairInput i j) = true) : False := by
  let L := formCuts t
  let s : Fin 5 → Finset (Fin L.length) := fun i =>
    Finset.univ.filter fun k => ((L.get k) i).isSome
  let b : Fin 5 → Fin L.length → Bool := fun i k => ((L.get k) i).getD false
  apply cFiveSeparatedImpossible s b
  · intro i
    have hcard : (s i).card = formDegree t i := by
      simpa [s, formDegree, L, List.ofFn_get] using
        (List.countP_ofFn (List.get L) (fun c => (c i).isSome)).symm
    rw [hcard]
    have hc := form_charge t i
    have ho := hocc i
    omega
  · intro i j hij
    obtain ⟨c, hc, hsep⟩ := form_pair_separator t i j (hp i j hij) (hs i) (hs j)
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hc
    change (formCuts t)[k.val] = c at hk
    rcases hsep with ⟨hci, hcj⟩ | ⟨hci, hcj⟩
    · refine ⟨k, ?_, ?_, ?_⟩ <;> simp [s, b, L, hk, hci, hcj]
    · refine ⟨k, ?_, ?_, ?_⟩ <;> simp [s, b, L, hk, hci, hcj]

section Generic
variable {α : Type} {β : Type}

def UC (G : Fin 4 → α → α → α) (A : Fin 4 → Prop) : ℕ → (α → Prop) → α → Prop
  | 0, S, f => S f
  | t + 1, S, f => UC G A t S f ∨
      ∃ k a b, A k ∧ S a ∧ S b ∧ UC G A t (fun w => w = G k a b ∨ S w) f

theorem UC_monoS (G : Fin 4 → α → α → α) (A : Fin 4 → Prop) :
    ∀ (t : ℕ) (S S' : α → Prop) (f : α), (∀ w, S w → S' w) → UC G A t S f → UC G A t S' f
  | 0, _, _, f, h, hu => h f hu
  | t + 1, S, S', f, h, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_monoS G A t S S' f h hu)
    · exact Or.inr ⟨k, a, b, hk, h a ha, h b hb,
        UC_monoS G A t _ _ f (fun w hw => hw.imp id (h w)) hu⟩

theorem UC_le {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} {t t' : ℕ} {S : α → Prop} {f : α}
    (h : t ≤ t') (hu : UC G A t S f) : UC G A t' S f := by
  induction h with
  | refl => exact hu
  | step _ ih => exact Or.inl ih

theorem UC_gate {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} {t : ℕ} {S : α → Prop} {f : α}
    (k : Fin 4) (a b : α) (hk : A k) (ha : S a) (hb : S b)
    (hu : UC G A t (fun w => w = G k a b ∨ S w) f) : UC G A (t + 1) S f :=
  Or.inr ⟨k, a, b, hk, ha, hb, hu⟩

theorem UC_map {G : Fin 4 → α → α → α} {G' : Fin 4 → β → β → β} {A : Fin 4 → Prop} (e : α → β)
    (he : ∀ k a b, e (G k a b) = G' k (e a) (e b)) :
    ∀ (t : ℕ) (S : α → Prop) (S' : β → Prop) (f : α), (∀ w, S w → S' (e w)) →
      UC G A t S f → UC G' A t S' (e f)
  | 0, _, _, f, h, hu => h f hu
  | t + 1, S, S', f, h, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_map e he t S S' f h hu)
    · refine Or.inr ⟨k, e a, e b, hk, h a ha, h b hb, UC_map e he t _ _ f ?_ hu⟩
      intro w hw
      rcases hw with rfl | hw
      · exact Or.inl (he k a b)
      · exact Or.inr (h w hw)

def TR (G : Fin 4 → α → α → α) (C : Fin 4 → α → α → Prop) (ys : List α) (t : ℕ)
    (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 ys →
    (∀ s xs zs, List.Perm xs zs → P s xs → P s zs) →
    (∀ s a b r (k : Fin 4) (u : ℕ), C k a b →
      P s (List.replicate (u + 1) (G k a b) ++ r) → P (s + 1) (a :: b :: r)) →
    P t ws

section Run
variable {G : Fin 4 → α → α → α} {C : Fin 4 → α → α → Prop} {ys : List α}

theorem TR.done : TR G C ys 0 ys := fun _ d _ _ => d

theorem TR.perm {s : ℕ} {xs zs : List α} (p : List.Perm xs zs) (h : TR G C ys s xs) :
    TR G C ys s zs := fun P d q st => q s xs zs p (h P d q st)

theorem TR.step {s : ℕ} {a b : α} {r : List α} (k : Fin 4) (u : ℕ) (hc : C k a b)
    (h : TR G C ys s (List.replicate (u + 1) (G k a b) ++ r)) :
    TR G C ys (s + 1) (a :: b :: r) := fun P d q st => st s a b r k u hc (h P d q st)

theorem TR.ind {P : ℕ → List α → Prop} {t : ℕ} {ws : List α} (h : TR G C ys t ws)
    (d : P 0 ys)
    (p : ∀ s xs zs, List.Perm xs zs → TR G C ys s xs → P s xs → P s zs)
    (st : ∀ s a b r (k : Fin 4) (u : ℕ), C k a b →
      TR G C ys s (List.replicate (u + 1) (G k a b) ++ r) →
      P s (List.replicate (u + 1) (G k a b) ++ r) → P (s + 1) (a :: b :: r)) : P t ws :=
  (h (fun s xs => TR G C ys s xs ∧ P s xs) ⟨TR.done, d⟩
    (fun s xs zs hp hx => ⟨TR.perm hp hx.1, p s xs zs hp hx.1 hx.2⟩)
    (fun s a b r k u hc hx => ⟨TR.step k u hc hx.1, st s a b r k u hc hx.1 hx.2⟩)).2

theorem TR.inv {t : ℕ} {ws : List α} (h : TR G C ys t ws) :
    (t = 0 → List.Perm ws ys) ∧
    (∀ s, t = s + 1 → ∃ (k : Fin 4) (u : ℕ) (a b : α) (r : List α), C k a b ∧
      List.Perm ws (a :: b :: r) ∧ TR G C ys s (List.replicate (u + 1) (G k a b) ++ r)) := by
  refine TR.ind (P := fun t ws => (t = 0 → List.Perm ws ys) ∧
    (∀ s, t = s + 1 → ∃ (k : Fin 4) (u : ℕ) (a b : α) (r : List α), C k a b ∧
      List.Perm ws (a :: b :: r) ∧ TR G C ys s (List.replicate (u + 1) (G k a b) ++ r))) h
    ⟨fun _ => List.Perm.refl _, fun s hs => by omega⟩ ?_ ?_
  · intro s xs zs hp _ ih
    refine ⟨fun h0 => hp.symm.trans (ih.1 h0), fun s' hs => ?_⟩
    obtain ⟨k, u, a, b, r, hc, hq, hr⟩ := ih.2 s' hs
    exact ⟨k, u, a, b, r, hc, hp.symm.trans hq, hr⟩
  · intro s a b r k u hc hr _
    refine ⟨fun h0 => by omega, fun s' hs => ?_⟩
    have : s = s' := by omega
    subst this
    exact ⟨k, u, a, b, r, hc, List.Perm.refl _, hr⟩

theorem TR.len {t : ℕ} {ws : List α} (h : TR G C ys t ws) : ws.length ≤ t + ys.length := by
  refine TR.ind (P := fun t ws => ws.length ≤ t + ys.length) h (by simp) ?_ ?_
  · intro s xs zs hp _ ih
    rw [← hp.length_eq]; exact ih
  · intro s a b r k u _ _ ih
    simp only [List.length_append, List.length_replicate, List.length_cons] at ih ⊢
    omega

theorem TR.monoC {C' : Fin 4 → α → α → Prop} (hC : ∀ k a b, C k a b → C' k a b) {t : ℕ}
    {ws : List α} (h : TR G C ys t ws) : TR G C' ys t ws :=
  TR.ind (P := fun t ws => TR G C' ys t ws) h TR.done (fun _ _ _ hp _ ih => TR.perm hp ih)
    (fun _ _ _ _ k u hc _ ih => TR.step k u (hC _ _ _ hc) ih)

end Run

def strictC (G : Fin 4 → α → α → α) (z : α) (A : Fin 4 → Prop) (I : α → Prop) :
    Fin 4 → α → α → Prop :=
  fun k a b => A k ∧ I a ∧ I b ∧ a ≠ b ∧ G k a b ≠ a ∧ G k a b ≠ b ∧ G k a b ≠ z

theorem normalize [DecidableEq α] (G : Fin 4 → α → α → α) (z : α) (A : Fin 4 → Prop)
    (I : α → Prop) (hI : ∀ k a b, I a → I b → I (G k a b))
    (hz1 : ∀ k b, G k z b = z ∨ G k z b = b) (hz2 : ∀ k a, G k a z = z ∨ G k a z = a)
    (hd : ∀ k a, G k a a = z ∨ G k a a = a) :
    ∀ (t : ℕ) (S : α → Prop) (f : α), (∀ w, S w → I w) → f ≠ z → UC G A t S f →
      ∃ t', t' ≤ t ∧ ∃ ws : List α, (∀ w ∈ ws, S w ∧ w ≠ z) ∧
        TR G (strictC G z A I) [f] t' ws
  | 0, S, f, _, hf, hu => ⟨0, le_rfl, [f], by simpa using ⟨hu, hf⟩, TR.done⟩
  | t + 1, S, f, hS, hf, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · obtain ⟨t', ht, ws, hws, hr⟩ := normalize G z A I hI hz1 hz2 hd t S f hS hf hu
      exact ⟨t', by omega, ws, hws, hr⟩
    · obtain ⟨t', ht, ws, hws, hr⟩ := normalize G z A I hI hz1 hz2 hd t _ f (by
        rintro w (rfl | hw)
        · exact hI k a b (hS a ha) (hS b hb)
        · exact hS w hw) hf hu
      by_cases hg : S (G k a b)
      · refine ⟨t', by omega, ws, fun w hw => ⟨?_, (hws w hw).2⟩, hr⟩
        rcases (hws w hw).1 with rfl | h
        · exact hg
        · exact h
      by_cases hc : G k a b ∈ ws
      · have hgz : G k a b ≠ z := (hws _ hc).2
        have hga : G k a b ≠ a := fun h => hg (by rw [h]; exact ha)
        have hgb : G k a b ≠ b := fun h => hg (by rw [h]; exact hb)
        have hab : a ≠ b := by
          rintro rfl
          rcases hd k a with h | h
          · exact hgz h
          · exact hga h
        have haz : a ≠ z := by
          rintro rfl
          rcases hz1 k b with h | h
          · exact hgz h
          · exact hgb h
        have hbz : b ≠ z := by
          rintro rfl
          rcases hz2 k a with h | h
          · exact hgz h
          · exact hga h
        obtain ⟨u, hu1⟩ : ∃ u, List.count (G k a b) ws = u + 1 :=
          ⟨List.count (G k a b) ws - 1, by have := List.count_pos_iff.2 hc; omega⟩
        have hperm : ws.Perm (List.replicate (u + 1) (G k a b) ++ ws.filter (· ≠ G k a b)) := by
          rw [← hu1, ← List.filter_eq]
          have := List.filter_append_perm (fun x => decide (x = G k a b)) ws
          refine this.symm.trans ?_
          simp
        refine ⟨t' + 1, by omega, a :: b :: ws.filter (· ≠ G k a b), ?_,
          TR.step k u ⟨hk, hS a ha, hS b hb, hab, hga, hgb, hgz⟩ (TR.perm hperm hr)⟩
        intro w hw
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hw
        rcases hw with rfl | rfl | ⟨hw, hne⟩
        · exact ⟨ha, haz⟩
        · exact ⟨hb, hbz⟩
        · rcases (hws w hw).1 with h | h
          · exact absurd h hne
          · exact ⟨h, (hws w hw).2⟩
      · refine ⟨t', by omega, ws, fun w hw => ⟨?_, (hws w hw).2⟩, hr⟩
        rcases (hws w hw).1 with rfl | h
        · exact absurd hw hc
        · exact h

theorem TR.map {G : Fin 4 → α → α → α} {G' : Fin 4 → β → β → β} {C : Fin 4 → α → α → Prop}
    {C' : Fin 4 → β → β → Prop} (e : α → β) (he : ∀ k a b, e (G k a b) = G' k (e a) (e b))
    (hC : ∀ k a b, C k a b → C' k (e a) (e b)) {ys : List α} {t : ℕ} {ws : List α}
    (h : TR G C ys t ws) : TR G' C' (ys.map e) t (ws.map e) := by
  refine TR.ind (P := fun t ws => TR G' C' (ys.map e) t (ws.map e)) h TR.done
    (fun _ _ _ hp _ ih => TR.perm (hp.map e) ih) ?_
  intro s a b r k u hc _ ih
  rw [List.map_append, List.map_replicate, he] at ih
  exact TR.step k u (hC _ _ _ hc) ih

theorem TR.rel {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} (R : α → α → Prop)
    (hR : ∀ k a a' b b', R a a' → R b b' → R (G k a b) (G k a' b')) {ys : List α} {t : ℕ}
    {ws : List α} (h : TR G (fun k _ _ => A k) ys t ws) :
    ∀ ws', List.Forall₂ R ws ws' →
      ∃ ys', List.Forall₂ R ys ys' ∧ TR G (fun k _ _ => A k) ys' t ws' := by
  refine TR.ind (P := fun t ws => ∀ ws', List.Forall₂ R ws ws' →
      ∃ ys', List.Forall₂ R ys ys' ∧ TR G (fun k _ _ => A k) ys' t ws') h
    (fun ws' hw => ⟨ws', hw, TR.done⟩) ?_ ?_
  · intro s xs zs hp _ ih zs' hz
    obtain ⟨xs', hx, hp'⟩ := List.perm_comp_forall₂ hp hz
    obtain ⟨ys', hy, hr⟩ := ih xs' hx
    exact ⟨ys', hy, TR.perm hp' hr⟩
  · intro s a b r k u hc _ ih ws' hw
    obtain ⟨a', t1, ha, ht1, rfl⟩ := List.forall₂_cons_left_iff.1 hw
    obtain ⟨b', r', hb, hr', rfl⟩ := List.forall₂_cons_left_iff.1 ht1
    have h1 : List.Forall₂ R (List.replicate (u + 1) (G k a b) ++ r)
        (List.replicate (u + 1) (G k a' b') ++ r') := by
      refine List.rel_append ?_ hr'
      generalize u + 1 = n
      induction n with
      | zero => exact List.Forall₂.nil
      | succ n ih => exact List.Forall₂.cons (hR k a a' b b' ha hb) ih
    obtain ⟨ys', hy, hrun⟩ := ih _ h1
    exact ⟨ys', hy, TR.step k u hc hrun⟩

end Generic

abbrev BF := (Fin 5 → Bool) → Bool

def gF (k : Fin 4) (a b : BF) : BF := fun x => zeroGate k (a x) (b x)

def var (i : Fin 5) : BF := fun x => x i

def gM (k a b : ℕ) : ℕ :=
  match k with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)

def gN (k : Fin 4) (a b : ℕ) : ℕ := gM k.val a b

theorem gN_testBit (k : Fin 4) (a b i : ℕ) :
    (gN k a b).testBit i = zeroGate k (a.testBit i) (b.testBit i) := by
  fin_cases k <;>
    simp [gN, gM, zeroGate, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem gN_zero_left (k : Fin 4) (b : ℕ) : gN k 0 b = 0 ∨ gN k 0 b = b := by
  fin_cases k <;> simp [gN, gM]

theorem gN_zero_right (k : Fin 4) (a : ℕ) : gN k a 0 = 0 ∨ gN k a 0 = a := by
  fin_cases k <;> simp [gN, gM]

theorem gN_self (k : Fin 4) (a : ℕ) : gN k a a = 0 ∨ gN k a a = a := by
  fin_cases k <;> simp [gN, gM]

theorem gN_lt (k : Fin 4) (a b : ℕ) (ha : a < 1024) (hb : b < 1024) : gN k a b < 1024 := by
  apply Nat.lt_pow_two_of_testBit (n := 10)
  intro i hi
  have hp : (1024 : ℕ) ≤ 2 ^ i :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi)
  rw [gN_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]
  fin_cases k <;> rfl

def enc {ρ : Type} (w : ρ → Bool) : List ρ → ℕ
  | [] => 0
  | p :: t => Nat.bit (w p) (enc w t)

theorem enc_testBit {ρ : Type} (w : ρ → Bool) : ∀ (l : List ρ) (j : ℕ),
    (enc w l).testBit j = (l.map w).getD j false
  | [], j => by simp [enc]
  | p :: t, 0 => by simp [enc]
  | p :: t, j + 1 => by simp [enc, Nat.testBit_bit_succ, enc_testBit w t j]

theorem enc_gate {ρ : Type} (k : Fin 4) (a b : ρ → Bool) (l : List ρ) :
    enc (fun r => zeroGate k (a r) (b r)) l = gN k (enc a l) (enc b l) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [gN_testBit, enc_testBit, enc_testBit, enc_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    fin_cases k <;> rfl

theorem enc_gF (k : Fin 4) (a b : BF) (l : List (Fin 5 → Bool)) :
    enc (gF k a b) l = gN k (enc a l) (enc b l) := enc_gate k a b l

theorem enc_lt {ρ : Type} (w : ρ → Bool) (l : List ρ) : enc w l < 2 ^ l.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [enc_testBit, List.getD_eq_default _ _ (by simp; omega)]

theorem TRN_det {C : Fin 4 → ℕ → ℕ → Prop} {y : ℕ} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [y] s ws) (i j : ℕ) :
    (∀ t ∈ ws, t.testBit i = t.testBit j) → y.testBit i = y.testBit j := by
  refine TR.ind (P := fun _ ws => (∀ t ∈ ws, t.testBit i = t.testBit j) →
    y.testBit i = y.testBit j) h (fun h => h y (by simp)) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht, gN_testBit, gN_testBit, hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

theorem TRN_zp {C : Fin 4 → ℕ → ℕ → Prop} {y : ℕ} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [y] s ws) (i : ℕ) :
    (∀ t ∈ ws, t.testBit i = false) → y.testBit i = false := by
  refine TR.ind (P := fun _ ws => (∀ t ∈ ws, t.testBit i = false) →
    y.testBit i = false) h (fun h => h y (by simp)) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht, gN_testBit, hz a (by simp), hz b (by simp)]
      fin_cases k <;> rfl
    · exact hz t (by simp [ht])

def sg (p t : ℕ) : ℕ := if t.testBit p then t ^^^ 1023 else t

def covB (f : ℕ → ℕ) (ws : List ℕ) : Bool :=
  ws.foldl (fun acc t => acc ||| f t) 0 &&& 1008 == 1008

def cov (ws : List ℕ) : Bool :=
  covB id ws && covB (sg 0) ws && covB (sg 1) ws && covB (sg 2) ws && covB (sg 3) ws

theorem fold_bit (f : ℕ → ℕ) (i : ℕ) : ∀ (ws : List ℕ) (a : ℕ),
    (ws.foldl (fun acc t => acc ||| f t) a).testBit i =
      (a.testBit i || ws.any fun t => (f t).testBit i)
  | [], a => by simp
  | t :: ws, a => by
    rw [List.foldl_cons, fold_bit f i ws, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem covB_iff (f : ℕ → ℕ) (ws : List ℕ) :
    covB f ws = true ↔
      ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ ws, (f t).testBit i = true := by
  unfold covB
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have h1 := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.and_true, fold_bit, Nat.zero_testBit, Bool.false_or,
      List.any_eq_true] at h1
    exact h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : (1008 : ℕ).testBit i
    · simp
    · rw [Bool.and_true, fold_bit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
      exact h i hi

theorem sg_bit (p t i : ℕ) (hi : (1008 : ℕ).testBit i = true) :
    (sg p t).testBit i = (t.testBit i != t.testBit p) := by
  have h1023 : (1023 : ℕ).testBit i = true := by
    have hlt : i < 10 := by
      by_contra hc
      have h2 : (1008 : ℕ) < 2 ^ i :=
        lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc))
      rw [Nat.testBit_lt_two_pow h2] at hi
      exact Bool.noConfusion hi
    interval_cases i <;> rfl
  have e : (sg p t).testBit i =
      if t.testBit p = true then (t.testBit i ^^ true) else t.testBit i := by
    unfold sg
    split_ifs with h
    · rw [Nat.testBit_xor, h1023]
    · rfl
  rw [e]
  cases t.testBit i <;> cases t.testBit p <;> rfl

theorem TRN_cov {C : Fin 4 → ℕ → ℕ → Prop} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [1008] s ws) : cov ws = true := by
  have hd := TRN_det h
  have hz := TRN_zp h
  have k1 : ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ ws, (id t).testBit i = true := by
    intro i hi
    by_contra hc
    have h1 : ∀ t ∈ ws, t.testBit i = false := by
      intro t ht
      by_contra h2
      exact hc ⟨t, ht, by simpa using h2⟩
    rw [hz i h1] at hi
    exact Bool.noConfusion hi
  have k2 : ∀ p, (1008 : ℕ).testBit p = false → ∀ i, (1008 : ℕ).testBit i = true →
      ∃ t ∈ ws, (sg p t).testBit i = true := by
    intro p hp i hi
    by_contra hc
    have h1 : ∀ t ∈ ws, t.testBit i = t.testBit p := by
      intro t ht
      by_contra h2
      refine hc ⟨t, ht, ?_⟩
      rw [sg_bit p t i hi]
      simpa using h2
    rw [hd i p h1, hp] at hi
    exact Bool.noConfusion hi
  simp only [cov, Bool.and_eq_true, covB_iff]
  exact ⟨⟨⟨⟨k1, k2 0 (by decide)⟩, k2 1 (by decide)⟩, k2 2 (by decide)⟩, k2 3 (by decide)⟩

def tryG (g a b : ℕ) (f : ℕ → Bool) : Bool :=
  match g with
  | 0 => false
  | g' + 1 => g' + 1 != a && g' + 1 != b && f (g' + 1)

theorem tryG_iff (g a b : ℕ) (f : ℕ → Bool) :
    tryG g a b f = true ↔ g ≠ 0 ∧ g ≠ a ∧ g ≠ b ∧ f g = true := by
  cases g <;> simp [tryG, and_assoc]

def search : ℕ → List ℕ → Bool
  | 0, ws => decide (ws = [1008])
  | s + 1, ws =>
    decide (ws.length ≤ s + 2) && cov ws &&
      ws.dedup.any fun a => ws.dedup.any fun b => decide (a < b) &&
        [0, 1, 2, 3].any fun k =>
          tryG (gM k a b) a b fun g =>
            (List.range (s + 3 - ws.length)).any fun u =>
              search s (List.replicate (u + 1) g ++ (ws.erase a).erase b)

theorem search_succ (s : ℕ) (ws : List ℕ) :
    search (s + 1) ws = true ↔ ws.length ≤ s + 2 ∧ cov ws = true ∧
      ∃ a ∈ ws, ∃ b ∈ ws, a < b ∧ ∃ k, k < 4 ∧ gM k a b ≠ 0 ∧ gM k a b ≠ a ∧ gM k a b ≠ b ∧
        ∃ u, u < s + 3 - ws.length ∧
          search s (List.replicate (u + 1) (gM k a b) ++ (ws.erase a).erase b) = true := by
  simp only [search, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_dedup,
    tryG_iff, List.mem_range, and_assoc]
  constructor
  · rintro ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h1, h2, a, ha, b, hb, hab, k, ?_, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  · rintro ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h1, h2, a, ha, b, hb, hab, k, ?_, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem cov_perm {xs zs : List ℕ} (hp : xs.Perm zs) (h : cov xs = true) : cov zs = true := by
  simp only [cov, Bool.and_eq_true, covB_iff] at h ⊢
  have key : ∀ f : ℕ → ℕ,
      (∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ xs, (f t).testBit i = true) →
      ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ zs, (f t).testBit i = true :=
    fun f hf i hi => let ⟨t, ht, h3⟩ := hf i hi; ⟨t, hp.mem_iff.1 ht, h3⟩
  exact ⟨⟨⟨⟨key _ h.1.1.1.1, key _ h.1.1.1.2⟩, key _ h.1.1.2⟩, key _ h.1.2⟩, key _ h.2⟩

theorem search_perm : ∀ (s : ℕ) (xs zs : List ℕ), xs.Perm zs → search s xs = true →
    search s zs = true
  | 0, xs, zs, hp, h => by
    simp only [search, decide_eq_true_eq] at h ⊢
    subst h
    exact List.perm_singleton.1 hp.symm
  | s + 1, xs, zs, hp, h => by
    rw [search_succ] at h ⊢
    obtain ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3, h4, h5, u, hu, h6⟩ := h
    refine ⟨hp.length_eq ▸ h1, cov_perm hp h2, a, hp.mem_iff.1 ha, b, hp.mem_iff.1 hb, hab, k,
      hk, h3, h4, h5, u, hp.length_eq ▸ hu, ?_⟩
    exact search_perm s _ _ (List.Perm.append_left _ ((hp.erase a).erase b)) h6

theorem gM_swap (k a b : ℕ) (hk : k < 4) :
    ∃ k', k' < 4 ∧ gM k' b a = gM k a b := by
  interval_cases k
  · exact ⟨0, by omega, by simp [gM, Nat.and_comm]⟩
  · exact ⟨1, by omega, by simp [gM, Nat.or_comm]⟩
  · exact ⟨3, by omega, by simp [gM, Nat.and_comm]⟩
  · exact ⟨2, by omega, by simp [gM, Nat.and_comm]⟩

abbrev NR (s : ℕ) (ws : List ℕ) : Prop :=
  TR gN (strictC gN 0 (fun _ => True) fun t => t < 1024) [1008] s ws

theorem run_search {s : ℕ} {ws : List ℕ} (h : NR s ws) : search s ws = true := by
  refine TR.ind (P := fun s ws => search s ws = true) h (by simp [search]) ?_ ?_
  · intro s xs zs hp _ ih
    exact search_perm s xs zs hp ih
  · intro s a b r k u hc hr ih
    have hrun := TR.step k u hc hr
    obtain ⟨-, -, -, hab, hga, hgb, hgz⟩ := hc
    have hlen := TR.len hr
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    rw [search_succ]
    refine ⟨by have := TR.len hrun; simpa using this, TRN_cov hrun, ?_⟩
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨a, by simp, b, by simp, hlt, k.val, k.isLt, hgz, hga, hgb, u, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · have : ((a :: b :: r).erase a).erase b = r := by simp
        rw [this]
        exact ih
    · obtain ⟨k', hk', he⟩ := gM_swap k.val a b k.isLt
      have he' : gM k' b a = gN k a b := he
      refine ⟨b, by simp, a, by simp, hlt, k', hk', by rw [he']; exact hgz, by rw [he']; exact hgb,
        by rw [he']; exact hga, u, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · rw [he']
        have : ((a :: b :: r).erase b).erase a = r := by
          rw [List.erase_cons_tail (by simpa using hab), List.erase_cons_head,
            List.erase_cons_head]
        rw [this]
        exact ih

def bperm (rho : List ℕ) (t : ℕ) : ℕ := enc (fun i => t.testBit i) rho

theorem bperm_gN (rho : List ℕ) (k : Fin 4) (a b : ℕ) :
    bperm rho (gN k a b) = gN k (bperm rho a) (bperm rho b) := by
  unfold bperm
  rw [← enc_gate]
  congr 1
  funext i
  exact gN_testBit k a b i

theorem NR_perm (rho : List ℕ) (hlen : rho.length = 10)
    (hinv : ∀ t, t < 1024 → bperm rho (bperm rho t) = t) (h0 : bperm rho 0 = 0)
    (h1008 : bperm rho 1008 = 1008) {s : ℕ} {ws : List ℕ} (h : NR s ws) :
    NR s (ws.map (bperm rho)) := by
  have hlt : ∀ t, bperm rho t < 1024 := fun t => by
    have := enc_lt (fun i => t.testBit i) rho
    rw [hlen] at this
    exact this
  have hinj : ∀ a b, a < 1024 → b < 1024 → bperm rho a = bperm rho b → a = b := by
    intro a b ha hb he
    rw [← hinv a ha, ← hinv b hb, he]
  have h1 := TR.map (C' := strictC gN 0 (fun _ => True) fun t => t < 1024) (bperm rho)
    (bperm_gN rho) (by
      rintro k a b ⟨hk, ha, hb, hab, hga, hgb, hgz⟩
      have hg := gN_lt k a b ha hb
      refine ⟨hk, hlt a, hlt b, fun e => hab (hinj a b ha hb e), ?_, ?_, ?_⟩
      · rw [← bperm_gN]; exact fun e => hga (hinj _ _ hg ha e)
      · rw [← bperm_gN]; exact fun e => hgb (hinj _ _ hg hb e)
      · rw [← bperm_gN, ← h0]; exact fun e => hgz (hinj _ _ hg (by norm_num) e)) h
  simp only [List.map_cons, List.map_nil, h1008] at h1
  exact h1

def mk (m0 m1 m2 m3 : ℕ) : List ℕ :=
  List.replicate m0 113 ++ List.replicate m1 402 ++ List.replicate m2 676 ++ List.replicate m3 840

theorem mk_perm (ws : List ℕ) (h : ∀ w ∈ ws, w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) :
    ws.Perm (mk (ws.count 113) (ws.count 402) (ws.count 676) (ws.count 840)) := by
  rw [List.perm_iff_count]
  intro a
  simp only [mk, List.count_append, List.count_replicate]
  by_cases h0 : a = 113
  · subst h0; simp
  by_cases h1 : a = 402
  · subst h1; simp
  by_cases h2 : a = 676
  · subst h2; simp
  by_cases h3 : a = 840
  · subst h3; simp
  have : a ∉ ws := fun hm => by rcases h a hm with h | h | h | h <;> contradiction
  simp [List.count_eq_zero_of_not_mem this, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]

def Good (s m0 m1 m2 m3 : ℕ) : Prop := ∃ ws : List ℕ, ws.Perm (mk m0 m1 m2 m3) ∧ NR s ws

def rho01 : List ℕ := [1, 0, 2, 3, 4, 7, 8, 5, 6, 9]

def rho12 : List ℕ := [0, 2, 1, 3, 5, 4, 6, 7, 9, 8]

def rho23 : List ℕ := [0, 1, 3, 2, 4, 6, 5, 8, 7, 9]

theorem inv01 : ∀ t, t < 1024 → bperm rho01 (bperm rho01 t) = t := by decide +kernel

theorem inv12 : ∀ t, t < 1024 → bperm rho12 (bperm rho12 t) = t := by decide +kernel

theorem inv23 : ∀ t, t < 1024 → bperm rho23 (bperm rho23 t) = t := by decide +kernel

theorem good01 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m1 m0 m2 m3 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho01), (hp.map _).trans ?_,
    NR_perm rho01 rfl inv01 (by decide) (by decide) hr⟩
  have e1 : bperm rho01 113 = 402 := by decide
  have e2 : bperm rho01 402 = 113 := by decide
  have e3 : bperm rho01 676 = 676 := by decide
  have e4 : bperm rho01 840 = 840 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good12 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m0 m2 m1 m3 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho12), (hp.map _).trans ?_,
    NR_perm rho12 rfl inv12 (by decide) (by decide) hr⟩
  have e1 : bperm rho12 113 = 113 := by decide
  have e2 : bperm rho12 402 = 676 := by decide
  have e3 : bperm rho12 676 = 402 := by decide
  have e4 : bperm rho12 840 = 840 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good23 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m0 m1 m3 m2 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho23), (hp.map _).trans ?_,
    NR_perm rho23 rfl inv23 (by decide) (by decide) hr⟩
  have e1 : bperm rho23 113 = 113 := by decide
  have e2 : bperm rho23 402 = 402 := by decide
  have e3 : bperm rho23 676 = 840 := by decide
  have e4 : bperm rho23 840 = 676 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good_sorted (s : ℕ) : ∀ (n m0 m1 m2 m3 : ℕ), m1 + 2 * m2 + 3 * m3 ≤ n →
    Good s m0 m1 m2 m3 →
    ∃ a b c d, d ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a + b + c + d = m0 + m1 + m2 + m3 ∧ Good s a b c d
  | 0, m0, m1, m2, m3, hn, h => ⟨m0, m1, m2, m3, by omega, by omega, by omega, rfl, h⟩
  | n + 1, m0, m1, m2, m3, hn, h => by
    by_cases h1 : m1 ≤ m0
    · by_cases h2 : m2 ≤ m1
      · by_cases h3 : m3 ≤ m2
        · exact ⟨m0, m1, m2, m3, h3, h2, h1, rfl, h⟩
        · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
            good_sorted s n m0 m1 m3 m2 (by omega) (good23 h)
          exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩
      · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
          good_sorted s n m0 m2 m1 m3 (by omega) (good12 h)
        exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩
    · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
        good_sorted s n m1 m0 m2 m3 (by omega) (good01 h)
      exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩

def searchS (s : ℕ) : Bool :=
  (List.range (s + 2)).any fun m0 => (List.range (m0 + 1)).any fun m1 =>
    (List.range (m1 + 1)).any fun m2 => (List.range (m2 + 1)).any fun m3 =>
      search s (mk m0 m1 m2 m3)

theorem run_searchS {s : ℕ} {ws : List ℕ} (h : NR s ws)
    (hw : ∀ w ∈ ws, w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) : searchS s = true := by
  have hp := mk_perm ws hw
  have hl := TR.len h
  rw [hp.length_eq] at hl
  simp only [mk, List.length_append, List.length_replicate, List.length_singleton] at hl
  obtain ⟨a, b, c, d, q1, q2, q3, q4, ws', hp', hr'⟩ :=
    good_sorted s _ _ _ _ _ le_rfl ⟨ws, hp, h⟩
  have hs := search_perm s _ _ hp' (run_search hr')
  simp only [searchS, List.any_eq_true, List.mem_range]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, hs⟩

set_option maxRecDepth 100000 in
theorem searchS_false : (List.range 7).all (fun s => !searchS s) = true := by
  decide +kernel

theorem U4 (ι : Fin 4 → Fin 5) (hι : Function.Injective ι) (F : BF)
    (hs : ∀ j, F (singleInput (ι j)) = false)
    (hp : ∀ j j', j ≠ j' → F (pairInput (ι j) (ι j')) = true) :
    ¬ UC gF (fun _ => True) 6 (fun w => ∃ j, w = var (ι j)) F := by
  intro hu
  let rows : List (Fin 5 → Bool) := [singleInput (ι 0), singleInput (ι 1), singleInput (ι 2),
    singleInput (ι 3), pairInput (ι 0) (ι 1), pairInput (ι 0) (ι 2), pairInput (ι 0) (ι 3),
    pairInput (ι 1) (ι 2), pairInput (ι 1) (ι 3), pairInput (ι 2) (ι 3)]
  have hF : enc F rows = 1008 := by
    simp only [rows, enc, hs, hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide),
      hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
    rfl
  have hv : ∀ j, enc (var (ι j)) rows = 113 ∨ enc (var (ι j)) rows = 402 ∨
      enc (var (ι j)) rows = 676 ∨ enc (var (ι j)) rows = 840 := by
    intro j
    fin_cases j <;>
      simp [rows, enc, var, singleInput, pairInput, hι.eq_iff, Nat.bit]
  have hu2 : UC gN (fun _ => True) 6
      (fun w => w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) (enc F rows) :=
    UC_map (fun w => enc w rows) (fun k a b => enc_gF k a b rows) 6 _ _ F
      (by rintro w ⟨j, rfl⟩; exact hv j) hu
  rw [hF] at hu2
  obtain ⟨t', ht, ws, hws, hr⟩ := normalize gN 0 (fun _ => True) (fun t => t < 1024) gN_lt
    gN_zero_left gN_zero_right gN_self 6 _ 1008
    (by rintro w (rfl | rfl | rfl | rfl) <;> norm_num) (by decide) hu2
  have h1 := run_searchS hr fun w hw => (hws w hw).1
  have h2 := searchS_false
  rw [List.all_eq_true] at h2
  have h3 := h2 t' (List.mem_range.2 (by omega))
  rw [h1] at h3
  exact Bool.noConfusion h3

def zF : BF := fun _ => false

def rst (p : Fin 5) (a : BF) : BF := fun x => a (Function.update x p false)

def ThrL (V : Fin 5 → Prop) (F : BF) : Prop :=
  (∀ i, V i → F (singleInput i) = false) ∧
    ∀ i j, V i → V j → i ≠ j → F (pairInput i j) = true

theorem gF_zero_left (k : Fin 4) (b : BF) : gF k zF b = zF ∨ gF k zF b = b := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_right (k : Fin 4) (a : BF) : gF k a zF = zF ∨ gF k a zF = a := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_self (k : Fin 4) (a : BF) : gF k a a = zF ∨ gF k a a = a := by
  fin_cases k
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_zero (k : Fin 4) : gF k zF zF = zF := by
  fin_cases k <;> exact funext fun x => by simp [gF, zF, zeroGate]

theorem upd_single {i p : Fin 5} (h : i ≠ p) :
    Function.update (singleInput i) p false = singleInput i := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [singleInput, Ne.symm h]
  · simp [Function.update_of_ne hm]

theorem upd_pair {i j p : Fin 5} (hi : i ≠ p) (hj : j ≠ p) :
    Function.update (pairInput i j) p false = pairInput i j := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [pairInput, Ne.symm hi, Ne.symm hj]
  · simp [Function.update_of_ne hm]

theorem rst_var_self (p : Fin 5) : rst p (var p) = zF :=
  funext fun x => by simp [rst, var, zF]

theorem rst_var_ne {i p : Fin 5} (h : i ≠ p) : rst p (var i) = var i :=
  funext fun x => by simp [rst, var, Function.update_of_ne h]

theorem var_inj {i j : Fin 5} (h : var i = var j) : i = j := by
  have := congrFun h (singleInput i)
  exact (by simpa [var, singleInput] using this : j = i).symm

theorem TRF_det {C : Fin 4 → BF → BF → Prop} {ys : List BF} {s : ℕ} {ws : List BF}
    (h : TR gF C ys s ws) (x x' : Fin 5 → Bool) :
    (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x' := by
  refine TR.ind (P := fun _ ws => (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x') h
    (fun h => h) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      show zeroGate k (a x) (b x) = zeroGate k (a x') (b x')
      rw [hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

def dcount (p : Fin 5) (ws : List BF) : ℕ := ws.countP fun w => decide (rst p w = zF)

theorem dcount_cons (p : Fin 5) (a : BF) (l : List BF) :
    dcount p (a :: l) = dcount p l + if rst p a = zF then 1 else 0 := by
  simp [dcount, List.countP_cons]

theorem dcount_rep (p : Fin 5) (n : ℕ) (g : BF) (r : List BF) :
    dcount p (List.replicate n g ++ r) = (if rst p g = zF then n else 0) + dcount p r := by
  simp only [dcount, List.countP_append, List.countP_replicate]
  split_ifs <;> simp_all

theorem pot_dead {A : Fin 4 → Prop} (p : Fin 5) {F : BF} (hF : rst p F ≠ zF) {s : ℕ}
    {ws : List BF} (h : TR gF (fun k _ _ => A k) [F] s ws) :
    dcount p ws ≤ s ∧ ∀ S : BF → Prop, (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) →
      UC gF A (s - dcount p ws) S (rst p F) := by
  refine TR.ind (P := fun s ws => dcount p ws ≤ s ∧ ∀ S : BF → Prop,
    (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) → UC gF A (s - dcount p ws) S (rst p F)) h ?_ ?_ ?_
  · refine ⟨by simp [dcount, hF], fun S hS => ?_⟩
    have : dcount p [F] = 0 := by simp [dcount, hF]
    rw [this]
    exact hS F (by simp) hF
  · intro s xs zs hp _ ih
    have hc : dcount p zs = dcount p xs := (hp.countP_eq _).symm
    rw [hc]
    exact ⟨ih.1, fun S hS => ih.2 S fun w hw => hS w (hp.mem_iff.1 hw)⟩
  · intro s a b r k u hk _ ih
    obtain ⟨ih1, ih2⟩ := ih
    have hg : rst p (gF k a b) = gF k (rst p a) (rst p b) := rfl
    rw [dcount_rep] at ih1 ih2
    rw [dcount_cons, dcount_cons]
    have hmem : ∀ (S : BF → Prop), (∀ w ∈ a :: b :: r, rst p w ≠ zF → S (rst p w)) →
        ∀ w ∈ r, rst p w ≠ zF → S (rst p w) := fun S hS w hw => hS w (by simp [hw])
    by_cases ha : rst p a = zF <;> by_cases hb : rst p b = zF
    · have hgz : rst p (gF k a b) = zF := by rw [hg, ha, hb, gF_zero_zero]
      simp only [hgz, ha, hb, ite_true] at ih1 ih2 ⊢
      refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
      intro w hw hwz
      rcases List.mem_append.1 hw with hw | hw
      · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
      · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hgb : rst p (gF k a b) = rst p b := by
          rcases gF_zero_left k (rst p b) with h | h
          · exact absurd (by rw [hg, ha, h]) hgz
          · rw [hg, ha, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgb]
          exact hS b (by simp) hb
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hga : rst p (gF k a b) = rst p a := by
          rcases gF_zero_right k (rst p a) with h | h
          · exact absurd (by rw [hg, hb, h]) hgz
          · rw [hg, hb, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hga]
          exact hS a (by simp) ha
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · simp only [hgz, ha, hb, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => ?_⟩
        have h1 := ih2 (fun w => w = gF k (rst p a) (rst p b) ∨ S w) (by
          intro w hw hwz
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (by rw [List.eq_of_mem_replicate hw, hg])
          · exact Or.inr (hmem S hS w hw hwz))
        have h2 := UC_gate k (rst p a) (rst p b) hk (hS a (by simp) ha) (hS b (by simp) hb) h1
        exact UC_le (by omega) h2

theorem ex_third : ∀ p q : Fin 5, ∃ r, r ≠ p ∧ r ≠ q := by decide

theorem thr_rst {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 5) :
    (∀ j, rst p F (singleInput (p.succAbove j)) = false) ∧
    (∀ j j', j ≠ j' → rst p F (pairInput (p.succAbove j) (p.succAbove j')) = true) := by
  refine ⟨fun j => ?_, fun j j' hj => ?_⟩
  · show F (Function.update (singleInput (p.succAbove j)) p false) = false
    rw [upd_single (Fin.succAbove_ne p j)]
    exact hF.1 _ trivial
  · show F (Function.update (pairInput (p.succAbove j) (p.succAbove j')) p false) = true
    rw [upd_pair (Fin.succAbove_ne p j) (Fin.succAbove_ne p j')]
    exact hF.2 _ _ trivial trivial fun h => hj (Fin.succAbove_right_injective h)

theorem thr_rst_ne {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 5) : rst p F ≠ zF := by
  intro h
  have := (thr_rst hF p).2 0 1 (by decide)
  rw [h] at this
  exact Bool.noConfusion this

theorem U5T {F : BF} (hF : ThrL (fun _ => True) F) {s : ℕ} {ws : List BF}
    (h : TR gF (fun _ _ _ => True) [F] s ws) (hw : ∀ w ∈ ws, ∃ i, w = var i) : 9 ≤ s := by
  rcases s with _ | s
  · have hp := (TR.inv h).1 rfl
    obtain ⟨i, hi⟩ := hw F (hp.mem_iff.2 (by simp))
    have := hF.1 i trivial
    rw [hi] at this
    simp [var, singleInput] at this
  · obtain ⟨k, u, a, b, r, -, hp, hr⟩ := (TR.inv h).2 s rfl
    obtain ⟨p, rfl⟩ := hw a (hp.mem_iff.2 (by simp))
    obtain ⟨q, rfl⟩ := hw b (hp.mem_iff.2 (by simp))
    have hcnt : dcount p ws = dcount p (var p :: var q :: r) := hp.countP_eq _
    have key : 2 ≤ dcount p ws := by
      rw [hcnt, dcount_cons, dcount_cons]
      by_cases hpq : p = q
      · subst hpq; simp [rst_var_self]
      by_cases hmem : var p ∈ r
      · have : 1 ≤ dcount p r := by
          unfold dcount
          exact List.countP_pos_iff.2 ⟨var p, hmem, by simp [rst_var_self]⟩
        simp only [rst_var_self, ite_true]
        omega
      exfalso
      have hrv : ∀ w ∈ r, ∃ i, i ≠ p ∧ w = var i := by
        intro w hw'
        obtain ⟨i, hi⟩ := hw w (hp.mem_iff.2 (by simp [hw']))
        refine ⟨i, ?_, hi⟩
        rintro rfl
        exact hmem (hi ▸ hw')
      obtain ⟨β, c, hβ⟩ := (zeroGate_canalizes k).1
      cases β
      · obtain ⟨r₀, hr1, hr2⟩ := ex_third p q
        have hd := TRF_det hr (pairInput p r₀) (singleInput r₀) (by
          intro w hw'
          rcases List.mem_append.1 hw' with hw' | hw'
          · rw [List.eq_of_mem_replicate hw']
            have e1 : var q (pairInput p r₀) = false := by
              simp [var, pairInput, Ne.symm hpq, Ne.symm hr2]
            have e2 : var q (singleInput r₀) = false := by simp [var, singleInput, Ne.symm hr2]
            show zeroGate k (var p _) (var q _) = zeroGate k (var p _) (var q _)
            rw [e1, e2, hβ, hβ]
          · obtain ⟨i, hi, rfl⟩ := hrv w hw'
            simp [var, pairInput, singleInput, hi]) F (by simp)
        rw [hF.1 r₀ trivial, hF.2 p r₀ trivial trivial (Ne.symm hr1)] at hd
        exact Bool.noConfusion hd
      · have hd := TRF_det hr (pairInput p q) (singleInput q) (by
          intro w hw'
          rcases List.mem_append.1 hw' with hw' | hw'
          · rw [List.eq_of_mem_replicate hw']
            have e1 : var q (pairInput p q) = true := by simp [var, pairInput]
            have e2 : var q (singleInput q) = true := by simp [var, singleInput]
            show zeroGate k (var p _) (var q _) = zeroGate k (var p _) (var q _)
            rw [e1, e2, hβ, hβ]
          · obtain ⟨i, hi, rfl⟩ := hrv w hw'
            simp [var, pairInput, singleInput, hi]) F (by simp)
        rw [hF.1 q trivial, hF.2 p q trivial trivial hpq] at hd
        exact Bool.noConfusion hd
    obtain ⟨h1, h2⟩ := pot_dead p (thr_rst_ne hF p) h
    have h3 := h2 (fun w => ∃ j, w = var (p.succAbove j)) (by
      intro w hw' hwz
      obtain ⟨i, rfl⟩ := hw w hw'
      by_cases hi : i = p
      · subst hi; exact absurd (rst_var_self i) hwz
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
        exact ⟨j, by rw [rst_var_ne hi, hj]⟩)
    by_contra hlt
    exact U4 p.succAbove Fin.succAbove_right_injective (rst p F) (thr_rst hF p).1
      (thr_rst hF p).2 (UC_le (by omega) h3)

theorem thr_ne_zero {F : BF} (hF : ThrL (fun _ => True) F) : F ≠ zF := by
  intro h
  have := hF.2 0 1 trivial trivial (by decide)
  rw [h] at this
  exact Bool.noConfusion this

theorem to_run {A : Fin 4 → Prop} {F : BF} (hF : ThrL (fun _ => True) F) {t : ℕ}
    (hu : UC gF A t (fun w => ∃ i, w = var i) F) :
    ∃ t', t' ≤ t ∧ ∃ ws : List BF, (∀ w ∈ ws, ∃ i, w = var i) ∧
      TR gF (fun k _ _ => A k) [F] t' ws := by
  obtain ⟨t', ht, ws, hws, hr⟩ := normalize gF zF A (fun _ => True) (fun _ _ _ _ _ => trivial)
    gF_zero_left gF_zero_right gF_self t _ F (fun _ _ => trivial) (thr_ne_zero hF) hu
  exact ⟨t', ht, ws, fun w hw => (hws w hw).1, TR.monoC (fun _ _ _ h => h.1) hr⟩

theorem U5 {F : BF} (hF : ThrL (fun _ => True) F) {t : ℕ}
    (hu : UC gF (fun _ => True) t (fun w => ∃ i, w = var i) F) : 9 ≤ t := by
  obtain ⟨t', ht, ws, hws, hr⟩ := to_run hF hu
  have := U5T hF hr hws
  omega

def MonoA : Fin 4 → Prop := fun k => k.val < 2

abbrev MR (ys : List BF) (s : ℕ) (ws : List BF) : Prop := TR gF (fun k _ _ => MonoA k) ys s ws

def outF (ys : List BF) : BF := fun x => ys.any fun y => y x

def otop (x : Fin 5) : BF := fun p => decide (∃ i, i ≠ x ∧ p i = true)

theorem mono_cases (k : Fin 4) (hk : MonoA k) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all [MonoA]

theorem gF_and (a b : BF) : gF 0 a b = fun p => a p && b p := rfl

theorem gF_or (a b : BF) : gF 1 a b = fun p => a p || b p := rfl

theorem UC_monoA {α : Type} {G : Fin 4 → α → α → α} {A A' : Fin 4 → Prop}
    (hA : ∀ k, A k → A' k) :
    ∀ (t : ℕ) (S : α → Prop) (f : α), UC G A t S f → UC G A' t S f
  | 0, _, _, hu => hu
  | t + 1, S, f, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_monoA hA t S f hu)
    · exact Or.inr ⟨k, a, b, hA k hk, ha, hb, UC_monoA hA t _ f hu⟩

theorem top_elim (O : BF) :
    ∀ (m : ℕ) (S : BF → Prop) (F : BF), (∀ w, S w → ∀ p, w p = true → O p = true) → F ≠ O →
      UC gF MonoA m (fun w => w = O ∨ S w) F → UC gF MonoA m S F
  | 0, S, F, _, hF, hu => by
    rcases hu with h | h
    · exact absurd h hF
    · exact h
  | m + 1, S, F, hS, hF, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (top_elim O m S F hS hF hu)
    · have hle : ∀ w, (w = O ∨ S w) → ∀ p, w p = true → O p = true := by
        rintro w (rfl | hw) p hp
        · exact hp
        · exact hS w hw p hp
      have free : (gF k a b = O ∨ S (gF k a b)) → UC gF MonoA (m + 1) S F := by
        intro hg
        refine Or.inl (top_elim O m S F hS hF (UC_monoS gF MonoA m _ _ F ?_ hu))
        rintro w (rfl | hw)
        · exact hg
        · exact hw
      by_cases hao : a = O
      · subst hao
        apply free
        rcases mono_cases k hk with rfl | rfl
        · have : gF 0 a b = b := by
            rw [gF_and]
            funext p
            cases hbp : b p
            · simp
            · simp [hle b hb p hbp]
          rw [this]; exact hb
        · have : gF 1 a b = a := by
            rw [gF_or]
            funext p
            cases hbp : b p
            · simp
            · simp [hle b hb p hbp]
          rw [this]; exact Or.inl rfl
      by_cases hbo : b = O
      · subst hbo
        apply free
        rcases mono_cases k hk with rfl | rfl
        · have : gF 0 a b = a := by
            rw [gF_and]
            funext p
            cases hap : a p
            · simp
            · simp [hle a ha p hap]
          rw [this]; exact ha
        · have : gF 1 a b = b := by
            rw [gF_or]
            funext p
            cases hap : a p
            · simp
            · simp [hle a ha p hap]
          rw [this]; exact Or.inl rfl
      have ha' : S a := ha.resolve_left hao
      have hb' : S b := hb.resolve_left hbo
      refine UC_gate k a b hk ha' hb' (top_elim O m _ F ?_ hF (UC_monoS gF MonoA m _ _ F ?_ hu))
      · rintro w (rfl | hw) p hp
        · rcases mono_cases k hk with rfl | rfl
          · rw [gF_and] at hp
            simp only [Bool.and_eq_true] at hp
            exact hS a ha' p hp.1
          · rw [gF_or] at hp
            simp only [Bool.or_eq_true] at hp
            rcases hp with hp | hp
            · exact hS a ha' p hp
            · exact hS b hb' p hp
        · exact hS w hw p hp
      · rintro w (rfl | rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)

theorem outF_true (ys : List BF) (p : Fin 5 → Bool) :
    outF ys p = true ↔ ∃ y ∈ ys, y p = true := by
  simp [outF]

theorem outF_congr (ys : List BF) (p p' : Fin 5 → Bool) (h : ∀ y ∈ ys, y p = y p') :
    outF ys p = outF ys p' := by
  rw [Bool.eq_iff_iff, outF_true, outF_true]
  constructor
  · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, by rw [← h y hy]; exact hp⟩
  · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, by rw [h y hy]; exact hp⟩

theorem or_chain : ∀ (ys : List BF) (y : BF), MR [outF (y :: ys)] ys.length (y :: ys)
  | [], y => by
    have : outF [y] = y := funext fun x => by simp [outF]
    rw [this]
    exact TR.done
  | y2 :: rest, y => by
    have h := or_chain rest (gF 1 y y2)
    have e : outF (gF 1 y y2 :: rest) = outF (y :: y2 :: rest) :=
      funext fun x => by simp [outF, gF_or, Bool.or_assoc]
    rw [e] at h
    exact TR.step (r := rest) 1 0 (by simp [MonoA]) h

theorem complete_run (y0 : BF) (yt : List BF) {s : ℕ} {ws : List BF} (h : MR (y0 :: yt) s ws) :
    MR [outF (y0 :: yt)] (s + yt.length) ws := by
  refine TR.ind (P := fun s ws => MR [outF (y0 :: yt)] (s + yt.length) ws) h ?_ ?_ ?_
  · rw [Nat.zero_add]; exact or_chain yt y0
  · intro s xs zs hp _ ih; exact TR.perm hp ih
  · intro s a b r k u hc _ ih
    have e : s + 1 + yt.length = s + yt.length + 1 := by omega
    rw [e]
    exact TR.step k u hc ih

theorem frame (h0 : BF) {ys : List BF} {s : ℕ} {ws : List BF} (h : MR ys s ws) :
    MR (h0 :: ys) s (h0 :: ws) := by
  refine TR.ind (P := fun s ws => MR (h0 :: ys) s (h0 :: ws)) h TR.done ?_ ?_
  · intro s xs zs hp _ ih; exact TR.perm (hp.cons h0) ih
  · intro s a b r k u hc _ ih
    have p1 : (a :: b :: h0 :: r).Perm (h0 :: a :: b :: r) :=
      List.perm_middle (l₁ := [a, b])
    have p2 : (h0 :: (List.replicate (u + 1) (gF k a b) ++ r)).Perm
        (List.replicate (u + 1) (gF k a b) ++ h0 :: r) := List.perm_middle.symm
    exact TR.perm p1 (TR.step k u hc (TR.perm p2 ih))

def XI (x : Fin 5) (w : BF) : Prop := ∀ p b, w (Function.update p x b) = w p

def MonoF (w : BF) : Prop :=
  ∀ p q : Fin 5 → Bool, (∀ i, p i = true → q i = true) → w p = true → w q = true

def InvX (x : Fin 5) (w : BF) : Prop := XI x w ∧ MonoF w ∧ w (fun _ => false) = false

theorem InvX_gate {x : Fin 5} {k : Fin 4} (hk : MonoA k) {a b : BF} (ha : InvX x a)
    (hb : InvX x b) : InvX x (gF k a b) := by
  rcases mono_cases k hk with rfl | rfl
  · refine ⟨fun p v => ?_, fun p q hpq h => ?_, ?_⟩
    · show (a _ && b _) = (a _ && b _)
      rw [ha.1 p v, hb.1 p v]
    · rw [gF_and] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨ha.2.1 p q hpq h.1, hb.2.1 p q hpq h.2⟩
    · show (a _ && b _) = false
      rw [ha.2.2]; rfl
  · refine ⟨fun p v => ?_, fun p q hpq h => ?_, ?_⟩
    · show (a _ || b _) = (a _ || b _)
      rw [ha.1 p v, hb.1 p v]
    · rw [gF_or] at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      exact h.imp (ha.2.1 p q hpq) (hb.2.1 p q hpq)
    · show (a _ || b _) = false
      rw [ha.2.2, hb.2.2]; rfl

theorem InvX_var {x m : Fin 5} (h : m ≠ x) : InvX x (var m) :=
  ⟨fun p v => by simp [var, Function.update_of_ne h], fun p q hpq hp => hpq m hp, rfl⟩

theorem mono_comm {k : Fin 4} (hk : MonoA k) (a b : BF) : gF k a b = gF k b a := by
  rcases mono_cases k hk with rfl | rfl
  · rw [gF_and, gF_and]; funext p; exact Bool.and_comm _ _
  · rw [gF_or, gF_or]; funext p; exact Bool.or_comm _ _

theorem upd_single_true (i x : Fin 5) :
    Function.update (singleInput i) x true = pairInput i x := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [pairInput]
  · simp [singleInput, pairInput, hm]

theorem single_eq_upd (x : Fin 5) :
    singleInput x = Function.update (fun _ => false) x true := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [singleInput]
  · simp [singleInput, hm]

theorem outF_rel (b' : BF) (p : Fin 5 → Bool) (hb : b' p = false) :
    ∀ (ys ys' : List BF), List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q) ys ys' →
      outF ys p = outF ys' p
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by
    have ih := outF_rel b' p hb _ _ t
    simp only [outF, List.any_cons] at ih ⊢
    rw [h p hb, ih]

def SUc (x : Fin 5) (y0 : BF) (yt : List BF) (s : ℕ) (r : List BF) : Prop :=
  ((if otop x ∈ r then 2 else 3) ≤ s + yt.length ∧
    ∀ S : BF → Prop, (∀ w ∈ r, S w) → S (otop x) →
      UC gF MonoA (s + yt.length - (if otop x ∈ r then 2 else 3)) S
        (rst x (outF (y0 :: yt)))) ∨
  ∃ (c : ℕ) (h0 : BF) (ys' : List BF) (s' : ℕ), s = s' + 1 ∧ ys'.length = yt.length + 1 ∧
    ThrL (fun _ => True) (outF (h0 :: ys')) ∧
    MR (h0 :: ys') s' (List.replicate (c + 1) (var x) ++ r)

theorem SU (x : Fin 5) (y0 : BF) (yt : List BF)
    (hF : ThrL (fun _ => True) (outF (y0 :: yt))) :
    ∀ (s : ℕ) (r : List BF), MR (y0 :: yt) s (var x :: r) → (∀ w ∈ r, InvX x w) →
      SUc x y0 yt s r := by
  intro s
  induction s with
  | zero =>
    intro r h _
    exfalso
    have hp := (TR.inv h).1 rfl
    have hm : var x ∈ y0 :: yt := hp.mem_iff.1 (by simp)
    have h1 : outF (y0 :: yt) (singleInput x) = true :=
      (outF_true _ _).2 ⟨var x, hm, by simp [var, singleInput]⟩
    rw [hF.1 x trivial] at h1
    exact Bool.noConfusion h1
  | succ s ih =>
    intro r h hinv
    obtain ⟨k, u, a, b, r₁, hk, hp, hr⟩ := (TR.inv h).2 s rfl
    have consume : ∀ b' : BF, r.Perm (b' :: r₁) → gF k a b = gF k (var x) b' →
        SUc x y0 yt (s + 1) r := by
      intro b' hrp hg
      unfold SUc
      rw [hg] at hr
      have hb' : InvX x b' := hinv b' (hrp.mem_iff.2 (by simp))
      have hr1 : ∀ w ∈ r₁, InvX x w := fun w hw => hinv w (hrp.mem_iff.2 (by simp [hw]))
      have sens : ∀ i, i ≠ x → gF k (var x) b' (pairInput i x) =
          gF k (var x) b' (singleInput i) → False := by
        intro i hi hgg
        have hd := TRF_det hr (pairInput i x) (singleInput i) (by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · rw [List.eq_of_mem_replicate hw]; exact hgg
          · rw [← upd_single_true]
            exact (hr1 w hw).1 _ _)
        have h2 := outF_congr _ _ _ hd
        rw [hF.1 i trivial, hF.2 i x trivial trivial hi] at h2
        exact Bool.noConfusion h2
      have hbx : ∀ i, i ≠ x → b' (pairInput i x) = b' (singleInput i) := fun i _ => by
        rw [← upd_single_true]; exact hb'.1 _ _
      have hv1 : ∀ i, var x (pairInput i x) = true := fun i => by simp [var, pairInput]
      have hv2 : ∀ i, i ≠ x → var x (singleInput i) = false := fun i hi => by
        simp [var, singleInput, Ne.symm hi]
      rcases mono_cases k hk with rfl | rfl
      · left
        have hone : ∀ i, i ≠ x → b' (singleInput i) = true := by
          intro i hi
          by_contra hc
          have hc' : b' (singleInput i) = false := by simpa using hc
          apply sens i hi
          rw [gF_and]
          show (var x _ && b' _) = (var x _ && b' _)
          rw [hbx i hi, hc', hv2 i hi]; simp
        have hbo : b' = otop x := by
          funext p
          rw [← hb'.1 p false]
          by_cases hex : ∃ i, i ≠ x ∧ p i = true
          · obtain ⟨i, hi, hpi⟩ := hex
            have : otop x p = true := by simp only [otop, decide_eq_true_eq]; exact ⟨i, hi, hpi⟩
            rw [this]
            refine hb'.2.1 (singleInput i) _ ?_ (hone i hi)
            intro m hm
            have : m = i := by simpa [singleInput] using hm
            subst this
            rw [Function.update_of_ne hi]; exact hpi
          · have : otop x p = false := by simp only [otop, decide_eq_false_iff_not]; exact hex
            rw [this]
            have hz : Function.update p x false = fun _ => false := by
              funext m
              by_cases hm : m = x
              · subst hm; simp
              · rw [Function.update_of_ne hm]
                by_contra hc
                exact hex ⟨m, hm, by simpa using hc⟩
            rw [hz]; exact hb'.2.2
        have hmem : otop x ∈ r := hrp.mem_iff.2 (by simp [hbo])
        have hdead : rst x (gF 0 (var x) b') = zF := by
          funext p
          show (var x _ && b' _) = false
          simp [var]
        have hc := complete_run y0 yt hr
        obtain ⟨hd1, hd2⟩ := pot_dead x (thr_rst_ne hF x) hc
        rw [dcount_rep] at hd1 hd2
        simp only [hdead, ite_true] at hd1 hd2
        simp only [hmem, ite_true]
        refine ⟨by omega, fun S hS _ => UC_le (by omega) (hd2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hdead) hwz
        · have : rst x w = w := funext fun p => (hr1 w hw).1 p false
          rw [this]
          exact hS w (hrp.mem_iff.2 (by simp [hw]))
      · right
        have hzero : ∀ i, b' (singleInput i) = false := by
          intro i
          by_cases hi : i = x
          · subst hi
            rw [single_eq_upd, hb'.1]; exact hb'.2.2
          · by_contra hc
            have hc' : b' (singleInput i) = true := by simpa using hc
            apply sens i hi
            rw [gF_or]
            show (var x _ || b' _) = (var x _ || b' _)
            rw [hbx i hi, hc', hv1 i]; simp
        have hrel : List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q)
            (List.replicate (u + 1) (gF 1 (var x) b') ++ r₁)
            (List.replicate (u + 1) (var x) ++ r₁) := by
          refine List.rel_append ?_ (List.forall₂_same.2 fun _ _ _ _ => rfl)
          generalize u + 1 = n
          induction n with
          | zero => exact List.Forall₂.nil
          | succ n ihn =>
            refine List.Forall₂.cons (fun q hq => ?_) ihn
            show (var x q || b' q) = var x q
            rw [hq]; simp
        obtain ⟨ys', hy, hrun⟩ := TR.rel (A := MonoA)
          (fun w w' => ∀ q, b' q = false → w q = w' q)
          (fun k a a' b b' ha hb q hq => by
            show zeroGate k (a q) (b q) = zeroGate k (a' q) (b' q)
            rw [ha q hq, hb q hq]) hr _ hrel
        refine ⟨u, b', ys', s, rfl, ?_, ⟨fun i _ => ?_, fun i j _ _ hij => ?_⟩, ?_⟩
        · have := hy.length_eq
          simpa using this.symm
        · have e := outF_rel b' (singleInput i) (hzero i) _ _ hy
          have h3 : outF (b' :: ys') (singleInput i) =
              (b' (singleInput i) || outF ys' (singleInput i)) := by simp [outF]
          rw [h3, hzero i, ← e, hF.1 i trivial]; rfl
        · have h3 : outF (b' :: ys') (pairInput i j) =
              (b' (pairInput i j) || outF ys' (pairInput i j)) := by simp [outF]
          rw [h3]
          cases hbp : b' (pairInput i j)
          · have e := outF_rel b' (pairInput i j) hbp _ _ hy
            rw [← e, hF.2 i j trivial trivial hij]; rfl
          · rfl
        · have p1 : (b' :: (List.replicate (u + 1) (var x) ++ r₁)).Perm
              (List.replicate (u + 1) (var x) ++ r) :=
            List.perm_middle.symm.trans (List.Perm.append_left _ hrp.symm)
          exact TR.perm p1 (frame b' hrun)
    by_cases hax : a = var x
    · subst hax
      exact consume b hp.cons_inv rfl
    by_cases hbx : b = var x
    · subst hbx
      have hp' : (var x :: r).Perm (var x :: a :: r₁) := hp.trans (List.Perm.swap _ _ _)
      exact consume a hp'.cons_inv (mono_comm hk a (var x))
    have hx1 : var x ∈ r₁ := by
      have : var x ∈ a :: b :: r₁ := hp.mem_iff.1 (by simp)
      simp only [List.mem_cons] at this
      rcases this with h1 | h1 | h1
      · exact absurd h1.symm hax
      · exact absurd h1.symm hbx
      · exact h1
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx1
    have hr2 : r.Perm (a :: b :: (l₁ ++ l₂)) := by
      have p1 : (a :: b :: (l₁ ++ var x :: l₂)).Perm (var x :: a :: b :: (l₁ ++ l₂)) :=
        List.perm_middle (l₁ := a :: b :: l₁)
      exact (hp.trans p1).cons_inv
    have ha : InvX x a := hinv a (hr2.mem_iff.2 (by simp))
    have hb : InvX x b := hinv b (hr2.mem_iff.2 (by simp))
    have hsub : ∀ w ∈ l₁ ++ l₂, w ∈ r := fun w hw => hr2.mem_iff.2 (by simp [List.mem_append.1 hw])
    have p2 : (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ var x :: l₂)).Perm
        (var x :: (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂))) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle
    have hinv2 : ∀ w ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂), InvX x w := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · rw [List.eq_of_mem_replicate hw]; exact InvX_gate hk ha hb
      · exact hinv w (hsub w hw)
    have hih := ih _ (TR.perm p2 hr) hinv2
    unfold SUc at hih ⊢
    rcases hih with ⟨hA1, hA2⟩ | ⟨c, h0, ys', s', hs', hl, hthr, hrun⟩
    · left
      by_cases hgo : gF k a b = otop x
      · have hm : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) := by
          rw [hgo]; simp
        simp only [hm, ite_true] at hA1 hA2
        refine ⟨by split_ifs <;> omega, fun S hS hSo => ?_⟩
        refine UC_le (by split_ifs <;> omega) (hA2 S ?_ hSo)
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgo]; exact hSo
        · exact hS w (hsub w hw)
      · have hiff : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) → otop x ∈ r := by
          intro hm
          rcases List.mem_append.1 hm with hm | hm
          · exact absurd (List.eq_of_mem_replicate hm).symm hgo
          · exact hsub _ hm
        have hcc : (if otop x ∈ r then 2 else 3) ≤
            (if otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) then 2 else 3) := by
          by_cases h1 : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂)
          · simp [h1, hiff h1]
          · simp only [h1, ite_false]; split_ifs <;> omega
        refine ⟨by omega, fun S hS hSo => ?_⟩
        have h1 := hA2 (fun w => w = gF k a b ∨ S w) (by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (List.eq_of_mem_replicate hw)
          · exact Or.inr (hS w (hsub w hw))) (Or.inr hSo)
        have h2 := UC_gate k a b hk (hS a (hr2.mem_iff.2 (by simp)))
          (hS b (hr2.mem_iff.2 (by simp))) h1
        exact UC_le (by omega) h2
    · right
      refine ⟨c, h0, ys', s' + 1, by omega, hl, hthr, ?_⟩
      have p3 : (List.replicate (c + 1) (var x) ++ r).Perm
          (a :: b :: (List.replicate (c + 1) (var x) ++ (l₁ ++ l₂))) := by
        refine (List.Perm.append_left _ hr2).trans ?_
        exact List.perm_middle.trans (List.Perm.cons a List.perm_middle)
      have p4 : (List.replicate (c + 1) (var x) ++
          (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂))).Perm
          (List.replicate (u + 1) (gF k a b) ++
            (List.replicate (c + 1) (var x) ++ (l₁ ++ l₂))) :=
        List.perm_append_comm_assoc _ _ _
      subst hs'
      exact TR.perm p3.symm (TR.step k u hk (TR.perm p4 hrun))

theorem map_perm_cons {β γ : Type} (f : β → γ) {l : List β} {a : γ} {r : List γ}
    (h : (l.map f).Perm (a :: r)) :
    ∃ x l', l.Perm (x :: l') ∧ f x = a ∧ (l'.map f).Perm r := by
  have ha : a ∈ l.map f := h.mem_iff.2 (by simp)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  refine ⟨x, l₁ ++ l₂, List.perm_middle, rfl, ?_⟩
  have h1 := (List.perm_middle (a := x) (l₁ := l₁) (l₂ := l₂)).map f
  exact (h1.symm.trans h).cons_inv

def occSum (ts : List (Formula 5)) (i : Fin 5) : ℕ := (ts.map fun t => formOcc t i).sum

theorem occSum_perm {ts ts' : List (Formula 5)} (h : ts.Perm ts') (i : Fin 5) :
    occSum ts i = occSum ts' i := (h.map _).sum_eq

theorem forest {ys : List BF} {s : ℕ} {ws : List BF} (h : MR ys s ws) :
    ∀ ts : List (Formula 5), (ts.map formEval).Perm ws → ws.length = s + ys.length →
      ∃ ts' : List (Formula 5), (ts'.map formEval).Perm ys ∧
        ∀ i, occSum ts' i = occSum ts i := by
  refine TR.ind (P := fun s ws => ∀ ts : List (Formula 5), (ts.map formEval).Perm ws →
    ws.length = s + ys.length → ∃ ts' : List (Formula 5), (ts'.map formEval).Perm ys ∧
      ∀ i, occSum ts' i = occSum ts i) h ?_ ?_ ?_
  · intro ts hts _
    exact ⟨ts, hts, fun _ => rfl⟩
  · intro s xs zs hp _ ih ts hts hlen
    exact ih ts (hts.trans hp.symm) (by rw [hp.length_eq]; exact hlen)
  · intro s a b r k u hk hr ih ts hts hlen
    have hl := TR.len hr
    simp only [List.length_append, List.length_replicate, List.length_cons] at hl hlen
    obtain rfl : u = 0 := by omega
    obtain ⟨ta, ts₁, hp1, rfl, h1⟩ := map_perm_cons formEval hts
    obtain ⟨tb, ts₂, hp2, rfl, h2⟩ := map_perm_cons formEval h1
    have hev : formEval (BinaryTree.node (Sum.inr (decide (k = 0))) ta tb : Formula 5) =
        gF k (formEval ta) (formEval tb) := by
      rcases mono_cases k hk with rfl | rfl
      · funext x; simp [formEval, gF_and]
      · funext x; simp [formEval, gF_or]
    obtain ⟨ts', hy, hocc⟩ := ih (BinaryTree.node (Sum.inr (decide (k = 0))) ta tb :: ts₂)
      (by
        rw [List.map_cons, hev]
        exact h2.cons _)
      (by simp only [List.length_append, List.length_replicate]; omega)
    refine ⟨ts', hy, fun i => ?_⟩
    rw [hocc i, occSum_perm hp1 i]
    have e2 := occSum_perm hp2 i
    simp only [occSum, List.map_cons, List.sum_cons, formOcc] at e2 ⊢
    omega

def orAll : List (Formula 5) → Formula 5
  | [] => BinaryTree.nil
  | t :: l => BinaryTree.node (Sum.inr false) t (orAll l)

theorem orAll_eval : ∀ (l : List (Formula 5)) (p : Fin 5 → Bool),
    formEval (orAll l) p = outF (l.map formEval) p
  | [], p => by simp [orAll, formEval, outF]
  | t :: l, p => by
    have ih := orAll_eval l p
    simp only [orAll, formEval, outF, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]

theorem orAll_occ : ∀ (l : List (Formula 5)) (i : Fin 5), formOcc (orAll l) i = occSum l i
  | [], i => by simp [orAll, formOcc, occSum]
  | t :: l, i => by
    have ih := orAll_occ l i
    simp only [orAll, formOcc, occSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

def leafF (i : Fin 5) : Formula 5 := BinaryTree.node (Sum.inl i) BinaryTree.nil BinaryTree.nil

theorem leaf_eval (idx : List (Fin 5)) : (idx.map leafF).map formEval = idx.map var := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  funext x
  simp [leafF, formEval, var]

theorem leaf_occ : ∀ (idx : List (Fin 5)) (i : Fin 5), occSum (idx.map leafF) i = idx.count i
  | [], i => by simp [occSum]
  | j :: idx, i => by
    have ih := leaf_occ idx i
    simp only [occSum, List.map_cons, List.sum_cons, leafF, formOcc, List.count_cons] at ih ⊢
    rw [ih]
    by_cases h : j = i
    · simp [h]; omega
    · simp [h]

theorem vars_list : ∀ (ws : List BF), (∀ w ∈ ws, ∃ i, w = var i) →
    ∃ idx : List (Fin 5), ws = idx.map var
  | [], _ => ⟨[], rfl⟩
  | w :: ws, h => by
    obtain ⟨i, rfl⟩ := h w (by simp)
    obtain ⟨idx, rfl⟩ := vars_list ws fun w hw => h w (by simp [hw])
    exact ⟨i :: idx, rfl⟩

theorem len_counts : ∀ (idx : List (Fin 5)),
    idx.length = idx.count 0 + idx.count 1 + idx.count 2 + idx.count 3 + idx.count 4
  | [] => rfl
  | j :: idx => by
    have ih := len_counts idx
    fin_cases j <;> simp <;> omega

theorem outF_perm {ys ys' : List BF} (h : ys.Perm ys') (p : Fin 5 → Bool) :
    outF ys p = outF ys' p := h.any_eq

theorem GS : ∀ (s : ℕ) (y0 : BF) (yt : List BF) (ws : List BF), MR (y0 :: yt) s ws →
    (∀ w ∈ ws, ∃ i, w = var i) → s + yt.length = 9 →
    ThrL (fun _ => True) (outF (y0 :: yt)) → False := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro y0 yt ws h hw hs hF
    have hlen := TR.len h
    obtain ⟨idx, rfl⟩ := vars_list ws hw
    have hpres : ∀ i, i ∈ idx := by
      intro i
      by_contra hi
      obtain ⟨j, hj, -⟩ := ex_third i i
      have hd := TRF_det h (pairInput i j) (singleInput j) (by
        intro w hw'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
        have : m ≠ i := fun e => hi (e ▸ hm)
        simp [var, pairInput, singleInput, this])
      have h2 := outF_congr _ _ _ hd
      rw [hF.1 j trivial, hF.2 i j trivial trivial (Ne.symm hj)] at h2
      exact Bool.noConfusion h2
    simp only [List.length_map, List.length_cons] at hlen
    by_cases hall : ∀ i, 2 ≤ idx.count i
    · have hc := len_counts idx
      have h0 := hall 0
      have h1 := hall 1
      have h2 := hall 2
      have h3 := hall 3
      have h4 := hall 4
      have hle : ∀ i, idx.count i ≤ 2 := by
        intro i
        fin_cases i
        · show idx.count 0 ≤ 2; omega
        · show idx.count 1 ≤ 2; omega
        · show idx.count 2 ≤ 2; omega
        · show idx.count 3 ≤ 2; omega
        · show idx.count 4 ≤ 2; omega
      obtain ⟨ts', hy, hocc⟩ := forest h (idx.map leafF) (by rw [leaf_eval])
        (by simp only [List.length_map, List.length_cons]; omega)
      refine no_readtwice_five (orAll ts') ?_ ?_ ?_
      · intro i; rw [orAll_occ, hocc, leaf_occ]; exact hle i
      · intro i; rw [orAll_eval, outF_perm hy]; exact hF.1 i trivial
      · intro i j hij; rw [orAll_eval, outF_perm hy]; exact hF.2 i j trivial trivial hij
    · obtain ⟨x, hx⟩ := not_forall.1 hall
      have hx1 : idx.count x = 1 := by
        have := List.count_pos_iff.2 (hpres x)
        omega
      have hp : (idx.map var).Perm (var x :: (idx.erase x).map var) :=
        (List.perm_cons_erase (hpres x)).map var
      have hnx : x ∉ idx.erase x := by
        intro hm
        have := List.count_pos_iff.2 hm
        rw [List.count_erase_self] at this
        omega
      have hinv : ∀ w ∈ (idx.erase x).map var, InvX x w := by
        intro w hw'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
        exact InvX_var fun e => hnx (e ▸ hm)
      have hsu := SU x y0 yt hF s _ (TR.perm hp h) hinv
      unfold SUc at hsu
      rcases hsu with ⟨hA1, hA2⟩ | ⟨c, h0, ys', s', hs', hl, hthr, hrun⟩
      · have hno : otop x ∉ (idx.erase x).map var := by
          intro hm
          obtain ⟨m, -, he⟩ := List.mem_map.1 hm
          obtain ⟨j, hj1, hj2⟩ := ex_third m x
          have h5 := congrFun he (singleInput j)
          have h6 : var m (singleInput j) = false := by simp [var, singleInput, Ne.symm hj1]
          have h7 : otop x (singleInput j) = true := by
            simp only [otop, decide_eq_true_eq]
            exact ⟨j, hj2, by simp [singleInput]⟩
          rw [h6, h7] at h5
          exact Bool.noConfusion h5
        simp only [hno, ite_false] at hA1 hA2
        have h6 := hA2 (fun w => w = otop x ∨ ∃ j, w = var (x.succAbove j)) (by
          intro w hw'
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
          have hmx : m ≠ x := fun e => hnx (e ▸ hm)
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hmx
          exact Or.inr ⟨j, by rw [hj]⟩) (Or.inl rfl)
        have h7 := top_elim (otop x) _ (fun w => ∃ j, w = var (x.succAbove j)) _ (by
          rintro w ⟨j, rfl⟩ p hp'
          simp only [otop, decide_eq_true_eq]
          exact ⟨x.succAbove j, Fin.succAbove_ne x j, hp'⟩) (by
          intro he
          have h8 := (thr_rst hF x).1 0
          rw [he] at h8
          have h9 : otop x (singleInput (x.succAbove 0)) = true := by
            simp only [otop, decide_eq_true_eq]
            exact ⟨x.succAbove 0, Fin.succAbove_ne x 0, by simp [singleInput]⟩
          rw [h9] at h8
          exact Bool.noConfusion h8) h6
        have h8 := UC_monoA (A' := fun _ => True) (fun _ _ => trivial) _ _ _ h7
        exact U4 x.succAbove Fin.succAbove_right_injective _ (thr_rst hF x).1 (thr_rst hF x).2
          (UC_le (by omega) h8)
      · refine ih s' (by omega) h0 ys' _ hrun ?_ (by omega) hthr
        intro w hw'
        rcases List.mem_append.1 hw' with hw' | hw'
        · exact ⟨x, List.eq_of_mem_replicate hw'⟩
        · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hw'
          exact ⟨m, rfl⟩

theorem M5 {F : BF} (hF : ThrL (fun _ => True) F) :
    ¬ UC gF MonoA 9 (fun w => ∃ i, w = var i) F := by
  intro hu
  obtain ⟨t', ht, ws, hws, hr⟩ := to_run hF hu
  have h9 := U5T hF (TR.monoC (fun _ _ _ _ => trivial) hr) hws
  have ht9 : t' = 9 := by omega
  subst ht9
  have e : outF [F] = F := funext fun x => by simp [outF]
  exact GS 9 F [] ws hr hws rfl (by rw [e]; exact hF)

end ThresholdFive

namespace ThresholdSix
open ThresholdFive (zeroGate UC UC_gate UC_le UC_monoS UC_map TR normalize singleInput pairInput)
open ThresholdFive.TR (ind inv len perm step done)
abbrev BF := (Fin 6 → Bool) → Bool

def gF (k : Fin 4) (a b : BF) : BF := fun x => zeroGate k (a x) (b x)

def var (i : Fin 6) : BF := fun x => x i

def zF : BF := fun _ => false

def rst (p : Fin 6) (a : BF) : BF := fun x => a (Function.update x p false)

def ThrL (V : Fin 6 → Prop) (F : BF) : Prop :=
  (∀ i, V i → F (singleInput i) = false) ∧
    ∀ i j, V i → V j → i ≠ j → F (pairInput i j) = true

theorem gF_zero_left (k : Fin 4) (b : BF) : gF k zF b = zF ∨ gF k zF b = b := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_right (k : Fin 4) (a : BF) : gF k a zF = zF ∨ gF k a zF = a := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_self (k : Fin 4) (a : BF) : gF k a a = zF ∨ gF k a a = a := by
  fin_cases k
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_zero (k : Fin 4) : gF k zF zF = zF := by
  fin_cases k <;> exact funext fun x => by simp [gF, zF, zeroGate]

theorem upd_single {i p : Fin 6} (h : i ≠ p) :
    Function.update (singleInput i) p false = singleInput i := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [singleInput, Ne.symm h]
  · simp [Function.update_of_ne hm]

theorem upd_pair {i j p : Fin 6} (hi : i ≠ p) (hj : j ≠ p) :
    Function.update (pairInput i j) p false = pairInput i j := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [pairInput, Ne.symm hi, Ne.symm hj]
  · simp [Function.update_of_ne hm]

theorem rst_var_self (p : Fin 6) : rst p (var p) = zF :=
  funext fun x => by simp [rst, var, zF]

theorem rst_var_ne {i p : Fin 6} (h : i ≠ p) : rst p (var i) = var i :=
  funext fun x => by simp [rst, var, Function.update_of_ne h]

theorem var_inj {i j : Fin 6} (h : var i = var j) : i = j := by
  have := congrFun h (singleInput i)
  exact (by simpa [var, singleInput] using this : j = i).symm

theorem TRF_det {C : Fin 4 → BF → BF → Prop} {ys : List BF} {s : ℕ} {ws : List BF}
    (h : TR gF C ys s ws) (x x' : Fin 6 → Bool) :
    (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x' := by
  refine TR.ind (P := fun _ ws => (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x') h
    (fun h => h) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      show zeroGate k (a x) (b x) = zeroGate k (a x') (b x')
      rw [hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

def dcount (p : Fin 6) (ws : List BF) : ℕ := ws.countP fun w => decide (rst p w = zF)

theorem dcount_cons (p : Fin 6) (a : BF) (l : List BF) :
    dcount p (a :: l) = dcount p l + if rst p a = zF then 1 else 0 := by
  simp [dcount, List.countP_cons]

theorem dcount_rep (p : Fin 6) (n : ℕ) (g : BF) (r : List BF) :
    dcount p (List.replicate n g ++ r) = (if rst p g = zF then n else 0) + dcount p r := by
  simp only [dcount, List.countP_append, List.countP_replicate]
  split_ifs <;> simp_all

theorem pot_dead {A : Fin 4 → Prop} (p : Fin 6) {F : BF} (hF : rst p F ≠ zF) {s : ℕ}
    {ws : List BF} (h : TR gF (fun k _ _ => A k) [F] s ws) :
    dcount p ws ≤ s ∧ ∀ S : BF → Prop, (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) →
      UC gF A (s - dcount p ws) S (rst p F) := by
  refine TR.ind (P := fun s ws => dcount p ws ≤ s ∧ ∀ S : BF → Prop,
    (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) → UC gF A (s - dcount p ws) S (rst p F)) h ?_ ?_ ?_
  · refine ⟨by simp [dcount, hF], fun S hS => ?_⟩
    have : dcount p [F] = 0 := by simp [dcount, hF]
    rw [this]
    exact hS F (by simp) hF
  · intro s xs zs hp _ ih
    have hc : dcount p zs = dcount p xs := (hp.countP_eq _).symm
    rw [hc]
    exact ⟨ih.1, fun S hS => ih.2 S fun w hw => hS w (hp.mem_iff.1 hw)⟩
  · intro s a b r k u hk _ ih
    obtain ⟨ih1, ih2⟩ := ih
    have hg : rst p (gF k a b) = gF k (rst p a) (rst p b) := rfl
    rw [dcount_rep] at ih1 ih2
    rw [dcount_cons, dcount_cons]
    have hmem : ∀ (S : BF → Prop), (∀ w ∈ a :: b :: r, rst p w ≠ zF → S (rst p w)) →
        ∀ w ∈ r, rst p w ≠ zF → S (rst p w) := fun S hS w hw => hS w (by simp [hw])
    by_cases ha : rst p a = zF <;> by_cases hb : rst p b = zF
    · have hgz : rst p (gF k a b) = zF := by rw [hg, ha, hb, gF_zero_zero]
      simp only [hgz, ha, hb, ite_true] at ih1 ih2 ⊢
      refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
      intro w hw hwz
      rcases List.mem_append.1 hw with hw | hw
      · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
      · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hgb : rst p (gF k a b) = rst p b := by
          rcases gF_zero_left k (rst p b) with h | h
          · exact absurd (by rw [hg, ha, h]) hgz
          · rw [hg, ha, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgb]
          exact hS b (by simp) hb
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hga : rst p (gF k a b) = rst p a := by
          rcases gF_zero_right k (rst p a) with h | h
          · exact absurd (by rw [hg, hb, h]) hgz
          · rw [hg, hb, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hga]
          exact hS a (by simp) ha
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · simp only [hgz, ha, hb, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => ?_⟩
        have h1 := ih2 (fun w => w = gF k (rst p a) (rst p b) ∨ S w) (by
          intro w hw hwz
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (by rw [List.eq_of_mem_replicate hw, hg])
          · exact Or.inr (hmem S hS w hw hwz))
        have h2 := UC_gate k (rst p a) (rst p b) hk (hS a (by simp) ha) (hS b (by simp) hb) h1
        exact UC_le (by omega) h2

theorem ex_third : ∀ p q : Fin 6, ∃ r, r ≠ p ∧ r ≠ q := by decide

theorem thr_rst {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 6) :
    (∀ j, rst p F (singleInput (p.succAbove j)) = false) ∧
    (∀ j j', j ≠ j' → rst p F (pairInput (p.succAbove j) (p.succAbove j')) = true) := by
  refine ⟨fun j => ?_, fun j j' hj => ?_⟩
  · show F (Function.update (singleInput (p.succAbove j)) p false) = false
    rw [upd_single (Fin.succAbove_ne p j)]
    exact hF.1 _ trivial
  · show F (Function.update (pairInput (p.succAbove j) (p.succAbove j')) p false) = true
    rw [upd_pair (Fin.succAbove_ne p j) (Fin.succAbove_ne p j')]
    exact hF.2 _ _ trivial trivial fun h => hj (Fin.succAbove_right_injective h)

theorem thr_rst_ne {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 6) : rst p F ≠ zF := by
  intro h
  have := (thr_rst hF p).2 0 1 (by decide)
  rw [h] at this
  exact Bool.noConfusion this

theorem thr_ne_zero {F : BF} (hF : ThrL (fun _ => True) F) : F ≠ zF := by
  intro h
  have := hF.2 0 1 trivial trivial (by decide)
  rw [h] at this
  exact Bool.noConfusion this

theorem to_run {A : Fin 4 → Prop} {F : BF} (hF : ThrL (fun _ => True) F) {t : ℕ}
    (hu : UC gF A t (fun w => ∃ i, w = var i) F) :
    ∃ t', t' ≤ t ∧ ∃ ws : List BF, (∀ w ∈ ws, ∃ i, w = var i) ∧
      TR gF (fun k _ _ => A k) [F] t' ws := by
  obtain ⟨t', ht, ws, hws, hr⟩ := normalize gF zF A (fun _ => True) (fun _ _ _ _ _ => trivial)
    gF_zero_left gF_zero_right gF_self t _ F (fun _ _ => trivial) (thr_ne_zero hF) hu
  exact ⟨t', ht, ws, fun w hw => (hws w hw).1, TR.monoC (fun _ _ _ h => h.1) hr⟩

def MonoA : Fin 4 → Prop := fun k => k.val < 2

abbrev MR (ys : List BF) (s : ℕ) (ws : List BF) : Prop := TR gF (fun k _ _ => MonoA k) ys s ws

def outF (ys : List BF) : BF := fun x => ys.any fun y => y x

def otop (x : Fin 6) : BF := fun p => decide (∃ i, i ≠ x ∧ p i = true)

theorem mono_cases (k : Fin 4) (hk : MonoA k) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all [MonoA]

theorem gF_and (a b : BF) : gF 0 a b = fun p => a p && b p := rfl

theorem gF_or (a b : BF) : gF 1 a b = fun p => a p || b p := rfl

theorem UC_monoA {α : Type} {G : Fin 4 → α → α → α} {A A' : Fin 4 → Prop}
    (hA : ∀ k, A k → A' k) :
    ∀ (t : ℕ) (S : α → Prop) (f : α), UC G A t S f → UC G A' t S f
  | 0, _, _, hu => hu
  | t + 1, S, f, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_monoA hA t S f hu)
    · exact Or.inr ⟨k, a, b, hA k hk, ha, hb, UC_monoA hA t _ f hu⟩

theorem top_elim (O : BF) :
    ∀ (m : ℕ) (S : BF → Prop) (F : BF), (∀ w, S w → ∀ p, w p = true → O p = true) → F ≠ O →
      UC gF MonoA m (fun w => w = O ∨ S w) F → UC gF MonoA m S F
  | 0, S, F, _, hF, hu => by
    rcases hu with h | h
    · exact absurd h hF
    · exact h
  | m + 1, S, F, hS, hF, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (top_elim O m S F hS hF hu)
    · have hle : ∀ w, (w = O ∨ S w) → ∀ p, w p = true → O p = true := by
        rintro w (rfl | hw) p hp
        · exact hp
        · exact hS w hw p hp
      have free : (gF k a b = O ∨ S (gF k a b)) → UC gF MonoA (m + 1) S F := by
        intro hg
        refine Or.inl (top_elim O m S F hS hF (UC_monoS gF MonoA m _ _ F ?_ hu))
        rintro w (rfl | hw)
        · exact hg
        · exact hw
      by_cases hao : a = O
      · subst hao
        apply free
        rcases mono_cases k hk with rfl | rfl
        · have : gF 0 a b = b := by
            rw [gF_and]
            funext p
            cases hbp : b p
            · simp
            · simp [hle b hb p hbp]
          rw [this]; exact hb
        · have : gF 1 a b = a := by
            rw [gF_or]
            funext p
            cases hbp : b p
            · simp
            · simp [hle b hb p hbp]
          rw [this]; exact Or.inl rfl
      by_cases hbo : b = O
      · subst hbo
        apply free
        rcases mono_cases k hk with rfl | rfl
        · have : gF 0 a b = a := by
            rw [gF_and]
            funext p
            cases hap : a p
            · simp
            · simp [hle a ha p hap]
          rw [this]; exact ha
        · have : gF 1 a b = b := by
            rw [gF_or]
            funext p
            cases hap : a p
            · simp
            · simp [hle a ha p hap]
          rw [this]; exact Or.inl rfl
      have ha' : S a := ha.resolve_left hao
      have hb' : S b := hb.resolve_left hbo
      refine UC_gate k a b hk ha' hb' (top_elim O m _ F ?_ hF (UC_monoS gF MonoA m _ _ F ?_ hu))
      · rintro w (rfl | hw) p hp
        · rcases mono_cases k hk with rfl | rfl
          · rw [gF_and] at hp
            simp only [Bool.and_eq_true] at hp
            exact hS a ha' p hp.1
          · rw [gF_or] at hp
            simp only [Bool.or_eq_true] at hp
            rcases hp with hp | hp
            · exact hS a ha' p hp
            · exact hS b hb' p hp
        · exact hS w hw p hp
      · rintro w (rfl | rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)

theorem outF_true (ys : List BF) (p : Fin 6 → Bool) :
    outF ys p = true ↔ ∃ y ∈ ys, y p = true := by
  simp [outF]

theorem outF_congr (ys : List BF) (p p' : Fin 6 → Bool) (h : ∀ y ∈ ys, y p = y p') :
    outF ys p = outF ys p' := by
  rw [Bool.eq_iff_iff, outF_true, outF_true]
  constructor
  · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, by rw [← h y hy]; exact hp⟩
  · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, by rw [h y hy]; exact hp⟩

theorem or_chain : ∀ (ys : List BF) (y : BF), MR [outF (y :: ys)] ys.length (y :: ys)
  | [], y => by
    have : outF [y] = y := funext fun x => by simp [outF]
    rw [this]
    exact TR.done
  | y2 :: rest, y => by
    have h := or_chain rest (gF 1 y y2)
    have e : outF (gF 1 y y2 :: rest) = outF (y :: y2 :: rest) :=
      funext fun x => by simp [outF, gF_or, Bool.or_assoc]
    rw [e] at h
    exact TR.step (r := rest) 1 0 (by simp [MonoA]) h

theorem complete_run (y0 : BF) (yt : List BF) {s : ℕ} {ws : List BF} (h : MR (y0 :: yt) s ws) :
    MR [outF (y0 :: yt)] (s + yt.length) ws := by
  refine TR.ind (P := fun s ws => MR [outF (y0 :: yt)] (s + yt.length) ws) h ?_ ?_ ?_
  · rw [Nat.zero_add]; exact or_chain yt y0
  · intro s xs zs hp _ ih; exact TR.perm hp ih
  · intro s a b r k u hc _ ih
    have e : s + 1 + yt.length = s + yt.length + 1 := by omega
    rw [e]
    exact TR.step k u hc ih

theorem frame (h0 : BF) {ys : List BF} {s : ℕ} {ws : List BF} (h : MR ys s ws) :
    MR (h0 :: ys) s (h0 :: ws) := by
  refine TR.ind (P := fun s ws => MR (h0 :: ys) s (h0 :: ws)) h TR.done ?_ ?_
  · intro s xs zs hp _ ih; exact TR.perm (hp.cons h0) ih
  · intro s a b r k u hc _ ih
    have p1 : (a :: b :: h0 :: r).Perm (h0 :: a :: b :: r) :=
      List.perm_middle (l₁ := [a, b])
    have p2 : (h0 :: (List.replicate (u + 1) (gF k a b) ++ r)).Perm
        (List.replicate (u + 1) (gF k a b) ++ h0 :: r) := List.perm_middle.symm
    exact TR.perm p1 (TR.step k u hc (TR.perm p2 ih))

def XI (x : Fin 6) (w : BF) : Prop := ∀ p b, w (Function.update p x b) = w p

def MonoF (w : BF) : Prop :=
  ∀ p q : Fin 6 → Bool, (∀ i, p i = true → q i = true) → w p = true → w q = true

def InvX (x : Fin 6) (w : BF) : Prop := XI x w ∧ MonoF w ∧ w (fun _ => false) = false

theorem InvX_gate {x : Fin 6} {k : Fin 4} (hk : MonoA k) {a b : BF} (ha : InvX x a)
    (hb : InvX x b) : InvX x (gF k a b) := by
  rcases mono_cases k hk with rfl | rfl
  · refine ⟨fun p v => ?_, fun p q hpq h => ?_, ?_⟩
    · show (a _ && b _) = (a _ && b _)
      rw [ha.1 p v, hb.1 p v]
    · rw [gF_and] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨ha.2.1 p q hpq h.1, hb.2.1 p q hpq h.2⟩
    · show (a _ && b _) = false
      rw [ha.2.2]; rfl
  · refine ⟨fun p v => ?_, fun p q hpq h => ?_, ?_⟩
    · show (a _ || b _) = (a _ || b _)
      rw [ha.1 p v, hb.1 p v]
    · rw [gF_or] at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      exact h.imp (ha.2.1 p q hpq) (hb.2.1 p q hpq)
    · show (a _ || b _) = false
      rw [ha.2.2, hb.2.2]; rfl

theorem InvX_var {x m : Fin 6} (h : m ≠ x) : InvX x (var m) :=
  ⟨fun p v => by simp [var, Function.update_of_ne h], fun p q hpq hp => hpq m hp, rfl⟩

theorem mono_comm {k : Fin 4} (hk : MonoA k) (a b : BF) : gF k a b = gF k b a := by
  rcases mono_cases k hk with rfl | rfl
  · rw [gF_and, gF_and]; funext p; exact Bool.and_comm _ _
  · rw [gF_or, gF_or]; funext p; exact Bool.or_comm _ _

theorem upd_single_true (i x : Fin 6) :
    Function.update (singleInput i) x true = pairInput i x := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [pairInput]
  · simp [singleInput, pairInput, hm]

theorem single_eq_upd (x : Fin 6) :
    singleInput x = Function.update (fun _ => false) x true := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [singleInput]
  · simp [singleInput, hm]

theorem outF_rel (b' : BF) (p : Fin 6 → Bool) (hb : b' p = false) :
    ∀ (ys ys' : List BF), List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q) ys ys' →
      outF ys p = outF ys' p
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by
    have ih := outF_rel b' p hb _ _ t
    simp only [outF, List.any_cons] at ih ⊢
    rw [h p hb, ih]

def SUc (x : Fin 6) (y0 : BF) (yt : List BF) (s : ℕ) (r : List BF) : Prop :=
  ((if otop x ∈ r then 2 else 3) ≤ s + yt.length ∧
    ∀ S : BF → Prop, (∀ w ∈ r, S w) → S (otop x) →
      UC gF MonoA (s + yt.length - (if otop x ∈ r then 2 else 3)) S
        (rst x (outF (y0 :: yt)))) ∨
  ∃ (c : ℕ) (h0 : BF) (ys' : List BF) (s' : ℕ), s = s' + 1 ∧ ys'.length = yt.length + 1 ∧
    ThrL (fun _ => True) (outF (h0 :: ys')) ∧
    MR (h0 :: ys') s' (List.replicate (c + 1) (var x) ++ r)

theorem SU (x : Fin 6) (y0 : BF) (yt : List BF)
    (hF : ThrL (fun _ => True) (outF (y0 :: yt))) :
    ∀ (s : ℕ) (r : List BF), MR (y0 :: yt) s (var x :: r) → (∀ w ∈ r, InvX x w) →
      SUc x y0 yt s r := by
  intro s
  induction s with
  | zero =>
    intro r h _
    exfalso
    have hp := (TR.inv h).1 rfl
    have hm : var x ∈ y0 :: yt := hp.mem_iff.1 (by simp)
    have h1 : outF (y0 :: yt) (singleInput x) = true :=
      (outF_true _ _).2 ⟨var x, hm, by simp [var, singleInput]⟩
    rw [hF.1 x trivial] at h1
    exact Bool.noConfusion h1
  | succ s ih =>
    intro r h hinv
    obtain ⟨k, u, a, b, r₁, hk, hp, hr⟩ := (TR.inv h).2 s rfl
    have consume : ∀ b' : BF, r.Perm (b' :: r₁) → gF k a b = gF k (var x) b' →
        SUc x y0 yt (s + 1) r := by
      intro b' hrp hg
      unfold SUc
      rw [hg] at hr
      have hb' : InvX x b' := hinv b' (hrp.mem_iff.2 (by simp))
      have hr1 : ∀ w ∈ r₁, InvX x w := fun w hw => hinv w (hrp.mem_iff.2 (by simp [hw]))
      have sens : ∀ i, i ≠ x → gF k (var x) b' (pairInput i x) =
          gF k (var x) b' (singleInput i) → False := by
        intro i hi hgg
        have hd := TRF_det hr (pairInput i x) (singleInput i) (by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · rw [List.eq_of_mem_replicate hw]; exact hgg
          · rw [← upd_single_true]
            exact (hr1 w hw).1 _ _)
        have h2 := outF_congr _ _ _ hd
        rw [hF.1 i trivial, hF.2 i x trivial trivial hi] at h2
        exact Bool.noConfusion h2
      have hbx : ∀ i, i ≠ x → b' (pairInput i x) = b' (singleInput i) := fun i _ => by
        rw [← upd_single_true]; exact hb'.1 _ _
      have hv1 : ∀ i, var x (pairInput i x) = true := fun i => by simp [var, pairInput]
      have hv2 : ∀ i, i ≠ x → var x (singleInput i) = false := fun i hi => by
        simp [var, singleInput, Ne.symm hi]
      rcases mono_cases k hk with rfl | rfl
      · left
        have hone : ∀ i, i ≠ x → b' (singleInput i) = true := by
          intro i hi
          by_contra hc
          have hc' : b' (singleInput i) = false := by simpa using hc
          apply sens i hi
          rw [gF_and]
          show (var x _ && b' _) = (var x _ && b' _)
          rw [hbx i hi, hc', hv2 i hi]; simp
        have hbo : b' = otop x := by
          funext p
          rw [← hb'.1 p false]
          by_cases hex : ∃ i, i ≠ x ∧ p i = true
          · obtain ⟨i, hi, hpi⟩ := hex
            have : otop x p = true := by simp only [otop, decide_eq_true_eq]; exact ⟨i, hi, hpi⟩
            rw [this]
            refine hb'.2.1 (singleInput i) _ ?_ (hone i hi)
            intro m hm
            have : m = i := by simpa [singleInput] using hm
            subst this
            rw [Function.update_of_ne hi]; exact hpi
          · have : otop x p = false := by simp only [otop, decide_eq_false_iff_not]; exact hex
            rw [this]
            have hz : Function.update p x false = fun _ => false := by
              funext m
              by_cases hm : m = x
              · subst hm; simp
              · rw [Function.update_of_ne hm]
                by_contra hc
                exact hex ⟨m, hm, by simpa using hc⟩
            rw [hz]; exact hb'.2.2
        have hmem : otop x ∈ r := hrp.mem_iff.2 (by simp [hbo])
        have hdead : rst x (gF 0 (var x) b') = zF := by
          funext p
          show (var x _ && b' _) = false
          simp [var]
        have hc := complete_run y0 yt hr
        obtain ⟨hd1, hd2⟩ := pot_dead x (thr_rst_ne hF x) hc
        rw [dcount_rep] at hd1 hd2
        simp only [hdead, ite_true] at hd1 hd2
        simp only [hmem, ite_true]
        refine ⟨by omega, fun S hS _ => UC_le (by omega) (hd2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hdead) hwz
        · have : rst x w = w := funext fun p => (hr1 w hw).1 p false
          rw [this]
          exact hS w (hrp.mem_iff.2 (by simp [hw]))
      · right
        have hzero : ∀ i, b' (singleInput i) = false := by
          intro i
          by_cases hi : i = x
          · subst hi
            rw [single_eq_upd, hb'.1]; exact hb'.2.2
          · by_contra hc
            have hc' : b' (singleInput i) = true := by simpa using hc
            apply sens i hi
            rw [gF_or]
            show (var x _ || b' _) = (var x _ || b' _)
            rw [hbx i hi, hc', hv1 i]; simp
        have hrel : List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q)
            (List.replicate (u + 1) (gF 1 (var x) b') ++ r₁)
            (List.replicate (u + 1) (var x) ++ r₁) := by
          refine List.rel_append ?_ (List.forall₂_same.2 fun _ _ _ _ => rfl)
          generalize u + 1 = n
          induction n with
          | zero => exact List.Forall₂.nil
          | succ n ihn =>
            refine List.Forall₂.cons (fun q hq => ?_) ihn
            show (var x q || b' q) = var x q
            rw [hq]; simp
        obtain ⟨ys', hy, hrun⟩ := TR.rel (A := MonoA)
          (fun w w' => ∀ q, b' q = false → w q = w' q)
          (fun k a a' b b' ha hb q hq => by
            show zeroGate k (a q) (b q) = zeroGate k (a' q) (b' q)
            rw [ha q hq, hb q hq]) hr _ hrel
        refine ⟨u, b', ys', s, rfl, ?_, ⟨fun i _ => ?_, fun i j _ _ hij => ?_⟩, ?_⟩
        · have := hy.length_eq
          simpa using this.symm
        · have e := outF_rel b' (singleInput i) (hzero i) _ _ hy
          have h3 : outF (b' :: ys') (singleInput i) =
              (b' (singleInput i) || outF ys' (singleInput i)) := by simp [outF]
          rw [h3, hzero i, ← e, hF.1 i trivial]; rfl
        · have h3 : outF (b' :: ys') (pairInput i j) =
              (b' (pairInput i j) || outF ys' (pairInput i j)) := by simp [outF]
          rw [h3]
          cases hbp : b' (pairInput i j)
          · have e := outF_rel b' (pairInput i j) hbp _ _ hy
            rw [← e, hF.2 i j trivial trivial hij]; rfl
          · rfl
        · have p1 : (b' :: (List.replicate (u + 1) (var x) ++ r₁)).Perm
              (List.replicate (u + 1) (var x) ++ r) :=
            List.perm_middle.symm.trans (List.Perm.append_left _ hrp.symm)
          exact TR.perm p1 (frame b' hrun)
    by_cases hax : a = var x
    · subst hax
      exact consume b hp.cons_inv rfl
    by_cases hbx : b = var x
    · subst hbx
      have hp' : (var x :: r).Perm (var x :: a :: r₁) := hp.trans (List.Perm.swap _ _ _)
      exact consume a hp'.cons_inv (mono_comm hk a (var x))
    have hx1 : var x ∈ r₁ := by
      have : var x ∈ a :: b :: r₁ := hp.mem_iff.1 (by simp)
      simp only [List.mem_cons] at this
      rcases this with h1 | h1 | h1
      · exact absurd h1.symm hax
      · exact absurd h1.symm hbx
      · exact h1
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx1
    have hr2 : r.Perm (a :: b :: (l₁ ++ l₂)) := by
      have p1 : (a :: b :: (l₁ ++ var x :: l₂)).Perm (var x :: a :: b :: (l₁ ++ l₂)) :=
        List.perm_middle (l₁ := a :: b :: l₁)
      exact (hp.trans p1).cons_inv
    have ha : InvX x a := hinv a (hr2.mem_iff.2 (by simp))
    have hb : InvX x b := hinv b (hr2.mem_iff.2 (by simp))
    have hsub : ∀ w ∈ l₁ ++ l₂, w ∈ r := fun w hw => hr2.mem_iff.2 (by simp [List.mem_append.1 hw])
    have p2 : (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ var x :: l₂)).Perm
        (var x :: (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂))) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle
    have hinv2 : ∀ w ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂), InvX x w := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · rw [List.eq_of_mem_replicate hw]; exact InvX_gate hk ha hb
      · exact hinv w (hsub w hw)
    have hih := ih _ (TR.perm p2 hr) hinv2
    unfold SUc at hih ⊢
    rcases hih with ⟨hA1, hA2⟩ | ⟨c, h0, ys', s', hs', hl, hthr, hrun⟩
    · left
      by_cases hgo : gF k a b = otop x
      · have hm : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) := by
          rw [hgo]; simp
        simp only [hm, ite_true] at hA1 hA2
        refine ⟨by split_ifs <;> omega, fun S hS hSo => ?_⟩
        refine UC_le (by split_ifs <;> omega) (hA2 S ?_ hSo)
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgo]; exact hSo
        · exact hS w (hsub w hw)
      · have hiff : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) → otop x ∈ r := by
          intro hm
          rcases List.mem_append.1 hm with hm | hm
          · exact absurd (List.eq_of_mem_replicate hm).symm hgo
          · exact hsub _ hm
        have hcc : (if otop x ∈ r then 2 else 3) ≤
            (if otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) then 2 else 3) := by
          by_cases h1 : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂)
          · simp [h1, hiff h1]
          · simp only [h1, ite_false]; split_ifs <;> omega
        refine ⟨by omega, fun S hS hSo => ?_⟩
        have h1 := hA2 (fun w => w = gF k a b ∨ S w) (by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (List.eq_of_mem_replicate hw)
          · exact Or.inr (hS w (hsub w hw))) (Or.inr hSo)
        have h2 := UC_gate k a b hk (hS a (hr2.mem_iff.2 (by simp)))
          (hS b (hr2.mem_iff.2 (by simp))) h1
        exact UC_le (by omega) h2
    · right
      refine ⟨c, h0, ys', s' + 1, by omega, hl, hthr, ?_⟩
      have p3 : (List.replicate (c + 1) (var x) ++ r).Perm
          (a :: b :: (List.replicate (c + 1) (var x) ++ (l₁ ++ l₂))) := by
        refine (List.Perm.append_left _ hr2).trans ?_
        exact List.perm_middle.trans (List.Perm.cons a List.perm_middle)
      have p4 : (List.replicate (c + 1) (var x) ++
          (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂))).Perm
          (List.replicate (u + 1) (gF k a b) ++
            (List.replicate (c + 1) (var x) ++ (l₁ ++ l₂))) :=
        List.perm_append_comm_assoc _ _ _
      subst hs'
      exact TR.perm p3.symm (TR.step k u hk (TR.perm p4 hrun))

theorem vars_list : ∀ (ws : List BF), (∀ w ∈ ws, ∃ i, w = var i) →
    ∃ idx : List (Fin 6), ws = idx.map var
  | [], _ => ⟨[], rfl⟩
  | w :: ws, h => by
    obtain ⟨i, rfl⟩ := h w (by simp)
    obtain ⟨idx, rfl⟩ := vars_list ws fun w hw => h w (by simp [hw])
    exact ⟨i :: idx, rfl⟩

theorem len_counts : ∀ (idx : List (Fin 6)),
    idx.length = idx.count 0 + idx.count 1 + idx.count 2 + idx.count 3 + idx.count 4 + idx.count 5
  | [] => rfl
  | j :: idx => by
    have ih := len_counts idx
    fin_cases j <;> simp <;> omega

theorem outF_perm {ys ys' : List BF} (h : ys.Perm ys') (p : Fin 6 → Bool) :
    outF ys p = outF ys' p := h.any_eq

theorem fiveRestriction (ι : Fin 5 → Fin 6) (inj : Function.Injective ι) (F : BF)
    (hs : ∀ j, F (singleInput (ι j))=false)
    (hp : ∀ j k, j≠k → F (pairInput (ι j) (ι k))=true)
    (h : UC gF MonoA 9 (fun w => ∃ j, w=var (ι j)) F) : False := by
  classical
  let embed (x : Fin 5 → Bool) (i : Fin 6) := if hh : ∃ j, ι j=i then x (Classical.choose hh) else false
  have atI (x : Fin 5 → Bool) (j : Fin 5) : embed x (ι j)=x j := by
    have hh : ∃ k, ι k=ι j := ⟨j,rfl⟩
    simp only [embed,dif_pos hh,inj (Classical.choose_spec hh)]
  have atOne (j : Fin 5) : embed (singleInput j)=singleInput (ι j) := by
    funext i
    by_cases e : ∃ k, ι k=i
    · obtain ⟨k,rfl⟩ := e
      simp [atI,singleInput,inj.eq_iff]
    · simp only [embed,dif_neg e,singleInput,Bool.false_eq,decide_eq_false_iff_not]
      exact (fun q => e ⟨j,q.symm⟩)
  have atTwo (j k : Fin 5) : embed (pairInput j k)=pairInput (ι j) (ι k) := by
    funext i
    by_cases e : ∃ r, ι r=i
    · obtain ⟨r,rfl⟩ := e
      simp [atI,pairInput,inj.eq_iff]
    · simp only [embed,dif_neg e,pairInput,Bool.false_eq,decide_eq_false_iff_not]
      rintro (q|q)
      · exact e ⟨j,q.symm⟩
      · exact e ⟨k,q.symm⟩
  let rel (w : BF) : ThresholdFive.BF := fun x => w (embed x)
  have smaller := UC_map (G' := ThresholdFive.gF) rel
    (fun _ _ _ => rfl) 9 _ (fun w => ∃ j, w=ThresholdFive.var j) F (by
      rintro w ⟨j,rfl⟩
      exact ⟨j,funext fun x => atI x j⟩) h
  apply ThresholdFive.M5 (F:=rel F) _ smaller
  exact ⟨fun j _ => by change F _ = false; rw [atOne,hs], fun j k _ _ ne => by
    change F _ = true; rw [atTwo,hp j k ne]⟩

end ThresholdSix

namespace ChargeTree9304
open Finset
open ThresholdFive (cCube cCubeMember cCubeVolume)

inductive Tree (α : Type) where
  | leaf (a : α)
  | node (isAnd : Bool) (l r : Tree α)

def gate (b x y : Bool) := if b then x && y else x || y

def eval {α : Type} (w : α → Bool) : Tree α → Bool
  | .leaf a => w a
  | .node b l r => gate b (eval w l) (eval w r)

def mass {α : Type} (w : α → ℕ) : Tree α → ℕ
  | .leaf a => w a
  | .node _ l r => mass w l + mass w r

def occ {α : Type} [DecidableEq α] (a : α) := mass (fun b => if b=a then 1 else 0)

def cut (x y : Bool) : Option Bool :=
  match x,y with
  | true,false => some false
  | false,true => some true
  | _,_ => none

def cuts {α I : Type} (w : I → α → Bool) : Tree α → List (I → Option Bool)
  | .leaf _ => []
  | .node b l r =>
    if b then (fun i => cut (eval (w i) l) (eval (w i) r)) :: (cuts w l ++ cuts w r)
    else cuts w l ++ cuts w r

def degree {I : Type} (ls : List (I → Option Bool)) (i : I) :=
  ls.countP fun c => (c i).isSome

def sides {I : Type} (c : I → Option Bool) (i j : I) :=
  (c i = some false ∧ c j = some true) ∨ (c i = some true ∧ c j = some false)

def separates {I : Type} (ls : List (I → Option Bool)) (i j : I) :=
  ∃ c ∈ ls, sides c i j

theorem charge {α I : Type} (w : I → α → Bool) (i : I) (t : Tree α) :
    degree (cuts w t) i + (eval (w i) t).toNat ≤ mass (fun a => (w i a).toNat) t := by
  induction t with
  | leaf a => simp [degree,cuts,eval,mass]
  | node b l r il ir =>
    cases b <;> cases el : eval (w i) l <;> cases er : eval (w i) r <;>
      simp [cuts,eval,gate,mass,degree,cut,el,er,List.countP_append] at * <;> omega

theorem separate {α I : Type} (w : I → α → Bool) (i j : I) (z : α → Bool) (R : Prop)
    (base : ∀ a, z a=true → w i a=false → w j a=false → R) (t : Tree α)
    (yes : eval z t=true) (noI : eval (w i) t=false) (noJ : eval (w j) t=false) :
    R ∨ separates (cuts w t) i j := by
  induction t with
  | leaf a => exact Or.inl (base a yes noI noJ)
  | node b l r il ir =>
    have left (h : R ∨ separates (cuts w l) i j) : R ∨ separates (cuts w (.node b l r)) i j := by
      rcases h with h|⟨c,hc,hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,by cases b <;> simp [cuts,hc],hs⟩
    have right (h : R ∨ separates (cuts w r) i j) : R ∨ separates (cuts w (.node b l r)) i j := by
      rcases h with h|⟨c,hc,hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,by cases b <;> simp [cuts,hc],hs⟩
    cases b with
    | false =>
      simp only [eval,gate,Bool.false_eq_true,ite_false,Bool.or_eq_true,Bool.or_eq_false_iff] at yes noI noJ
      exact yes.elim (fun h => left (il h noI.1 noJ.1)) (fun h => right (ir h noI.2 noJ.2))
    | true =>
      simp only [eval,gate,ite_true,Bool.and_eq_true] at yes noI noJ
      have lift (h : sides (fun x => cut (eval (w x) l) (eval (w x) r)) i j) :
          R ∨ separates (cuts w (.node true l r)) i j := Or.inr ⟨_,by simp [cuts],h⟩
      cases li : eval (w i) l <;> cases ri : eval (w i) r <;>
        cases lj : eval (w j) l <;> cases rj : eval (w j) r <;>
        simp only [li,ri,lj,rj,Bool.and_true,Bool.and_false] at noI noJ <;> try contradiction
      all_goals first
        | exact left (il yes.1 li lj)
        | exact right (ir yes.2 ri rj)
        | exact lift (by simp [sides,cut,li,ri,lj,rj])
        | simp_all

theorem degreeAppend {I : Type} (a b : List (I → Option Bool)) (i : I) :
    degree (a++b) i = degree a i + degree b i := by simp [degree,List.countP_append]

theorem pack {I : Type} [Fintype I] [DecidableEq I] (ls : List (I → Option Bool))
    (S : Finset I) (sep : ∀ i∈S, ∀ j∈S, i≠j → separates ls i j) (D : Finset I) (incl : D⊆S)
    (d : ℕ) (small : ∀ i∈D, degree ls i ≤ d) : D.card ≤ 2^d ∧ (D.card=2^d → D=S) := by
  classical
  let part (i : I) := (univ : Finset (Fin ls.length)).filter fun k => ((ls.get k) i).isSome
  let bits (i : I) (k : Fin ls.length) := ((ls.get k) i).getD false
  let cube (i : I) := cCube (part i) (bits i)
  let N := 2^ls.length
  have Npos : 0<N := Nat.two_pow_pos _
  have area (i : I) : (cube i).card * 2^(degree ls i) = N := by
    have sz : (part i).card = degree ls i := by
      simpa [part,degree,List.ofFn_get] using (List.countP_ofFn (List.get ls) (fun c => (c i).isSome)).symm
    simpa [cube,N,sz] using cCubeVolume (part i) (bits i)
  have disj : (S : Set I).PairwiseDisjoint cube := by
    intro i hi j hj ne
    obtain ⟨c,hc,colors⟩ := sep i hi j hj ne
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hc
    change ls[k.val] = c at hk
    apply disjoint_left.mpr
    intro w wi wj
    have a := (cCubeMember (part i) (bits i) w).mp wi
    have b := (cCubeMember (part j) (bits j) w).mp wj
    rcases colors with ⟨l,r⟩|⟨l,r⟩ <;>
      have p := a k (by simp [part,hk,l]) <;>
      have q := b k (by simp [part,hk,r]) <;>
      simp [bits,hk,l,r] at p q <;> exact Bool.noConfusion (p.symm.trans q)
  have cap : (∑ i∈S,(cube i).card) ≤ N := by
    rw [←card_biUnion disj]
    simpa [N] using card_le_univ (S.biUnion cube)
  have hD : D.card*N ≤ (∑ i∈D,(cube i).card)*2^d := by
    calc
      _ = ∑ _i∈D,N := by simp
      _ ≤ ∑ i∈D,(cube i).card*2^d := sum_le_sum fun i hi => by
        rw [←area i]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (small i hi))
      _ = _ := (sum_mul _ _ _).symm
  have cmp := sum_le_sum_of_subset (f:=fun i => (cube i).card) incl
  have lim := Nat.mul_le_mul_right (2^d) (cmp.trans cap)
  have bound : D.card ≤ 2^d := by
    by_contra! more
    have := Nat.mul_lt_mul_of_pos_right more Npos
    nlinarith
  refine ⟨bound,?_⟩
  intro exactD
  apply eq_of_subset_of_card_le incl
  by_contra! lt
  obtain ⟨z,zS,zD⟩ := exists_mem_notMem_of_card_lt_card lt
  have pos : 0<(cube z).card := by
    by_contra! h
    have key := area z
    rw [Nat.le_zero.mp h,zero_mul] at key
    omega
  have extra := sum_le_sum_of_subset (f:=fun i => (cube i).card) (insert_subset zS incl)
  rw [sum_insert zD] at extra
  have strict : (∑ i∈D,(cube i).card) < N := by omega
  have := Nat.mul_lt_mul_of_pos_right strict (Nat.two_pow_pos d)
  rw [exactD] at hD
  nlinarith

end ChargeTree9304

namespace ChargeTree9304
open Finset
open ThresholdFive (singleInput pairInput)

abbrev X := Fin 6
def plug (p : Tree X) (x : X → Bool) : Option X → Bool
  | none => eval x p
  | some i => x i

def combineTop {α : Type} (b : Bool) (l r : Option (Tree α)) : Option (Tree α) :=
  match l,r with
  | some a,some c => some (.node b a c)
  | none,r => if b then r else none
  | l,none => if b then l else none

def setTop {α : Type} : Tree (Option α) → Option (Tree α)
  | .leaf none => none
  | .leaf (some i) => some (.leaf i)
  | .node b l r => combineTop b (setTop l) (setTop r)

def runTop {α : Type} (x : α → Bool) (t : Option (Tree α)) := t.elim true (eval x)
def countTop {α : Type} [DecidableEq α] (i : α) (t : Option (Tree α)) := t.elim 0 (occ i)

theorem evalTop {α : Type} (t : Tree (Option α)) (x : α → Bool) :
    runTop x (setTop t) = eval (fun a => a.elim true x) t := by
  induction t with
  | leaf i => cases i <;> rfl
  | node b l r hl hr =>
    rw [eval,←hl,←hr]
    cases b <;> cases a : setTop l <;> cases c : setTop r <;>
      simp [setTop,combineTop,a,c,runTop,eval,gate]

theorem occTop {α : Type} [DecidableEq α] (t : Tree (Option α)) (i : α) :
    countTop i (setTop t) ≤ occ (some i) t := by
  induction t with
  | leaf j => cases j <;> simp [countTop,setTop,occ,mass]
  | node b l r il ir =>
    change _ ≤ occ (some i) l + occ (some i) r
    cases b <;> cases a : setTop l <;> cases c : setTop r <;>
      simp [setTop,combineTop,a,c,countTop,occ,mass] at * <;> omega

theorem evalMono {α : Type} (t : Tree α) {x y : α → Bool} (le : ∀ i, x i=true → y i=true) :
    eval x t=true → eval y t=true := by
  induction t with
  | leaf i => exact le i
  | node b l r il ir =>
    cases b <;> simp [eval,gate] <;> grind

theorem singMass (t : Tree X) (i : X) :
    mass (fun a => (singleInput i a).toNat) t = occ i t := by
  unfold occ
  congr 1
  funext a; by_cases h : a=i <;> simp [singleInput,h]

theorem plugMassOff (p : Tree X) (q : Tree (Option X)) (i : X) (off : eval (singleInput i) p=false) :
    mass (fun a => (plug p (singleInput i) a).toNat) q=occ (some i) q := by
  unfold occ
  congr 1
  funext a
  cases a with
  | none => simp [plug,off]
  | some j => by_cases h : j=i <;> simp [plug,singleInput,h]

theorem rawSep (t : Tree X) (i j : X) (yes : eval (pairInput i j) t=true)
    (noI : eval (singleInput i) t=false) (noJ : eval (singleInput j) t=false) :
    separates (cuts singleInput t) i j := by
  refine (separate singleInput i j (pairInput i j) False ?_ t yes noI noJ).resolve_left id
  intro a pos ni nj
  simp [pairInput,singleInput] at *
  tauto

theorem noFork (p : Tree X) (q : Tree (Option X))
    (raw : ∀ i, occ i p + occ (some i) q ≤ 2)
    (hs : ∀ i, eval (plug p (singleInput i)) q=false)
    (hp : ∀ i j, i≠j → eval (plug p (pairInput i j)) q=true) : False := by
  classical
  let on := univ.filter fun i : X => eval (singleInput i) p=true
  let off := (univ : Finset X) \ on
  let cs := cuts singleInput p ++ cuts (fun i : X => plug p (singleInput i)) q
  have allSep (i j : X) (ne : i≠j) : separates cs i j := by
    have h := separate (fun i : X => plug p (singleInput i)) i j (plug p (pairInput i j))
      (separates (cuts singleInput p) i j) (by
        intro a pos ni nj
        cases a with
        | none => exact rawSep p i j pos ni nj
        | some k =>
          simp [plug,pairInput,singleInput] at *
          tauto) q (hp i j ne) (hs i) (hs j)
    rcases h with ⟨c,hc,sc⟩|⟨c,hc,sc⟩ <;> exact ⟨c,by simp [cs,hc],sc⟩
  have cold (i : X) (hi : i∈off) : eval (singleInput i) p=false := by
    have := (mem_sdiff.mp hi).2
    simpa [on] using this
  have limited (i : X) (hi : i∈off) : degree cs i ≤ 2 := by
    have a := charge singleInput i p
    have b := charge (fun i : X => plug p (singleInput i)) i q
    rw [singMass,cold i hi] at a
    rw [plugMassOff p q i (cold i hi)] at b
    change degree (_++_) i ≤ 2
    rw [degreeAppend]
    have := raw i
    omega
  have packOff := pack cs univ (fun i _ j _ ne => allSep i j ne) off (subset_univ off) 2 limited
  have off3 : off.card≤3 := by
    by_contra! high
    have same := packOff.2 (by norm_num at *; omega)
    have num : off.card=6 := by simp [same]
    have le := packOff.1
    norm_num at le
    omega
  have total : off.card+on.card=6 := by
    simpa [off] using card_sdiff_add_card_eq_card (subset_univ on)
  have existsOn : on.Nonempty := card_pos.mp (by omega)
  have hot (i : X) (hi : i∈on) : eval (singleInput i) p=true := (mem_filter.mp hi).2
  have hotPair (i j : X) (hi : i∈on) : eval (pairInput i j) p=true :=
    evalMono p (fun k h => by simpa [singleInput,pairInput,of_decide_eq_true h] using (by simp : i=i)) (hot i hi)
  have topAgree (x : X → Bool) (h : eval x p=true) :
      runTop x (setTop q) = eval (plug p x) q := by
    rw [evalTop]
    congr 1
    funext a
    cases a <;> simp [plug,h]
  cases top : setTop q with
  | none =>
    obtain ⟨i,hi⟩ := existsOn
    have z := (topAgree (singleInput i) (hot i hi)).trans (hs i)
    rw [top] at z
    exact Bool.noConfusion z
  | some q' =>
    have single (i : X) (hi : i∈on) : eval (singleInput i) q'=false := by
      simpa [top,runTop] using (topAgree (singleInput i) (hot i hi)).trans (hs i)
    have paired (i j : X) (hi : i∈on) (ne : i≠j) : eval (pairInput i j) q'=true := by
      simpa [top,runTop] using (topAgree (pairInput i j) (hotPair i j hi)).trans (hp i j ne)
    have a := pack (cuts singleInput q') on (fun i hi j hj ne =>
      rawSep q' i j (paired i j hi ne) (single i hi) (single j hj)) on (by rfl) 1 (by
        intro i hi
        have pUse := charge singleInput i p
        rw [singMass,hot i hi] at pUse
        have one := occTop q i
        rw [top] at one
        change occ i q' ≤ _ at one
        have gateUse := charge singleInput i q'
        rw [singMass] at gateUse
        have budget := raw i
        simp only [Bool.toNat_true] at pUse
        omega)
    have ct := a.1
    norm_num at ct
    omega

end ChargeTree9304

namespace ChargeTree9304
open ThresholdSix
open ThresholdFive (TR map_perm_cons singleInput pairInput)
open Finset

def run {α : Type} (σ : α → BF) (t : Tree α) : BF :=
  fun x => eval (fun a => σ a x) t

def stock {α : Type} [DecidableEq α] (i : α) (ts : List (Tree α)) :=
  (ts.map (occ i)).sum

theorem stockPerm {α : Type} [DecidableEq α] (i : α) {xs ys : List (Tree α)} (hp : xs.Perm ys) :
    stock i xs=stock i ys := (hp.map _).sum_eq

theorem consumeTrees {α : Type} [DecidableEq α] (σ : α → BF) (k : Fin 4) (hk : MonoA k)
    {a b : BF} {r : List BF} (ts : List (Tree α)) (hs : (ts.map (run σ)).Perm (a::b::r)) :
    ∃ v t2, run σ v=gF k a b ∧ (t2.map (run σ)).Perm r ∧
      ∀ i, occ i v + stock i t2=stock i ts := by
  obtain ⟨l,t1,first,rfl,rem1⟩ := map_perm_cons (run σ) hs
  obtain ⟨r',t2,second,rfl,rem2⟩ := map_perm_cons (run σ) rem1
  refine ⟨.node (decide (k=0)) l r',t2,?_,rem2,?_⟩
  · rcases mono_cases k hk with rfl|rfl <;> rfl
  · intro i
    have a := stockPerm i first
    have b := stockPerm i second
    change occ i l + occ i r' + stock i t2=stock i ts
    simp only [stock,List.map_cons,List.sum_cons] at a b ⊢
    omega

theorem freeForest {α : Type} [DecidableEq α] (σ : α → BF) {F : BF} {s : ℕ} {ws : List BF}
    (h : MR [F] s ws) (ts : List (Tree α)) (acts : (ts.map (run σ)).Perm ws)
    (full : ws.length=s+1) :
    ∃ t : Tree α, run σ t=F ∧ ∀ i, occ i t=stock i ts := by
  induction s generalizing ws ts with
  | zero =>
    have hp := acts.trans ((TR.inv h).1 rfl)
    obtain ⟨t,t2,per,e,tail⟩ := map_perm_cons _ hp
    have empty : t2=[] := List.length_eq_zero_iff.mp (by simpa using tail.length_eq)
    subst t2
    refine ⟨t,e,fun i => ?_⟩
    rw [stockPerm i per]; simp [stock]
  | succ s ih =>
    obtain ⟨k,u,a,b,r,hk,perm,hr⟩ := (TR.inv h).2 s rfl
    have cap := TR.len hr
    have len := perm.length_eq
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil] at cap len
    obtain rfl : u=0 := by omega
    obtain ⟨v,t2,val,rem,cost⟩ := consumeTrees σ k hk ts (acts.trans perm)
    obtain ⟨t,hev,ct⟩ := ih hr (v::t2)
      (by simpa only [Nat.zero_add,List.map_cons,List.replicate_one,List.singleton_append,val] using rem.cons (gF k a b))
      (by simp; omega)
    refine ⟨t,hev,fun i => (ct i).trans (?_ : stock i (v::t2)=stock i ts)⟩
    exact cost i

def raiseT {α : Type} : Tree α → Tree (Option α)
  | .leaf a => .leaf (some a)
  | .node b l r => .node b (raiseT l) (raiseT r)

def withGate (v : Tree X) (a : Option X) : BF := fun x => plug v x a

theorem runRaise (p t : Tree X) : run (withGate p) (raiseT t)=run var t := by
  funext x
  induction t with
  | leaf a => rfl
  | node b l r il ir =>
    change gate b (run (withGate p) (raiseT l) x) (run (withGate p) (raiseT r) x) = gate b (run var l x) (run var r x)
    rw [il,ir]

theorem occRaise (t : Tree X) (i : X) : occ (some i) (raiseT t)=occ i t := by
  induction t with
  | leaf a => simp [occ,raiseT,mass]
  | node b l r il ir => exact congrArg₂ (·+·) il ir

theorem oneForest {F : BF} {s : ℕ} {ws : List BF} (h : MR [F] s ws)
    (ts : List (Tree X)) (acts : (ts.map (run var)).Perm ws) (full : ws.length=s) :
    ∃ (v : Tree X) (t : Tree (Option X)), run (withGate v) t=F ∧
      ∀ i, occ i v+occ (some i) t=stock i ts := by
  induction s generalizing ws ts with
  | zero =>
    have len := ((TR.inv h).1 rfl).length_eq
    simp only [List.length_cons,List.length_nil] at len
    omega
  | succ s ih =>
    obtain ⟨k,u,a,b,r,hk,perm,hr⟩ := (TR.inv h).2 s rfl
    have cap := TR.len hr
    have len := perm.length_eq
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil] at cap len
    obtain ⟨v,t2,val,rem,cost⟩ := consumeTrees var k hk ts (acts.trans perm)
    have choices : u=0 ∨ u=1 := by omega
    rcases choices with rfl|rfl
    · obtain ⟨p,t,he,ct⟩ := ih hr (v::t2)
        (by simpa only [Nat.zero_add,List.map_cons,List.replicate_one,List.singleton_append,val] using rem.cons (gF k a b))
        (by simp; omega)
      exact ⟨p,t,he,fun i => (ct i).trans (cost i)⟩
    · let fresh : Tree (Option X) := .leaf none
      have rem' : ((t2.map raiseT).map (run (withGate v))).Perm r := by
        simpa only [List.map_map,Function.comp_def,runRaise] using rem
      have hval : run (withGate v) fresh=gF k a b := val
      let remaining := fresh :: fresh :: t2.map raiseT
      obtain ⟨t,he,ct⟩ := freeForest (withGate v) hr remaining
        (by simpa [remaining,hval] using (rem'.cons (gF k a b)).cons (gF k a b))
        (by simp; omega)
      refine ⟨v,t,he,fun i => ?_⟩
      rw [ct]
      have eq : stock (some i) remaining=stock i t2 := by
        simp [stock,remaining,fresh,occ,mass,List.map_map,Function.comp_def,
          show ∀ a : Tree X, mass (fun b : Option X => if b=some i then 1 else 0) (raiseT a)=occ i a from fun a => occRaise a i]
      rw [eq,cost i]

theorem rawStock (idx : List X) (i : X) : stock i (idx.map Tree.leaf)=idx.count i := by
  induction idx with
  | nil => rfl
  | cons a l ih =>
    simp only [stock,List.map_cons,List.sum_cons,occ,mass,List.count_cons] at ih ⊢
    rw [ih]
    by_cases ne : a=i <;> simp [ne] <;> omega

theorem manyLeaves (F : BF) (hF : ThrL (fun _ => True) F) (idx : List X) (s : ℕ)
    (h : MR [F] s (idx.map var)) (many : ∀ i, 2 ≤ idx.count i) (small : s≤12) : False := by
  classical
  have cap := TR.len h
  simp only [List.length_map,List.length_cons,List.length_nil] at cap
  have count := len_counts idx
  have sumLo (i : X) := many i
  have h0 := sumLo 0
  have h1 := sumLo 1
  have h2 := sumLo 2
  have h3 := sumLo 3
  have h4 := sumLo 4
  have h5 := sumLo 5
  have perm : ((idx.map Tree.leaf).map (run var)).Perm (idx.map var) := by
    rw [List.map_map]
    exact List.Perm.refl _
  by_cases full : idx.length=s+1
  · obtain ⟨t,e,ct⟩ := freeForest var h (idx.map Tree.leaf) perm (by simpa using full)
    have deg (i : X) : degree (cuts singleInput t) i ≤ idx.count i := by
      have a := charge singleInput i t
      rw [singMass,ct,rawStock] at a
      omega
    let D := (univ : Finset X).filter fun i => 2=idx.count i
    have sep (i j : X) (ne : i≠j) : separates (cuts singleInput t) i j :=
      rawSep t i j ((congrFun e _).trans (hF.2 i j trivial trivial ne))
        ((congrFun e _).trans (hF.1 i trivial)) ((congrFun e _).trans (hF.1 j trivial))
    have bound := (pack (cuts singleInput t) univ (fun i _ j _ ne => sep i j ne) D (subset_univ D) 2 (by
      intro i hi
      have := (mem_filter.mp hi).2
      have := deg i
      omega)).1
    have sumD : ∑ i : X, (if i∈D then 2 else 3 : ℕ) ≤ ∑ i : X, idx.count i := by
      apply sum_le_sum
      intro i _
      by_cases hi : i∈D
      · simp only [hi,ite_true]; exact many i
      · have diff : 2≠idx.count i := by simpa [D] using hi
        simp only [hi,ite_false]
        have := many i
        omega
    rw [sum_ite] at sumD
    have sizeOff : ((univ : Finset X).filter fun i => i∉D).card = 6-D.card := by
      have eq : ((univ : Finset X).filter fun i => i∉D)=univ\D := by ext; simp
      rw [eq,card_sdiff_of_subset (subset_univ D)]; simp
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,sizeOff] at sumD
    simp only [Fin.sum_univ_six] at sumD
    change D.card*2+(6-D.card)*3 ≤ idx.count 0+idx.count 1+idx.count 2+idx.count 3+idx.count 4+idx.count 5 at sumD
    norm_num at bound
    omega
  · have exactLen : idx.length=s := by omega
    obtain ⟨v,t,e,ct⟩ := oneForest h (idx.map Tree.leaf) perm (by simpa using exactLen)
    have max (i : X) : idx.count i ≤ 2 := by
      fin_cases i <;> first
      | change idx.count 0 ≤ 2; omega
      | change idx.count 1 ≤ 2; omega
      | change idx.count 2 ≤ 2; omega
      | change idx.count 3 ≤ 2; omega
      | change idx.count 4 ≤ 2; omega
      | change idx.count 5 ≤ 2; omega
    apply noFork v t (fun i => by rw [ct,rawStock]; exact max i)
    · intro i
      exact (congrFun e _).trans (hF.1 i trivial)
    · intro i j ne
      exact (congrFun e _).trans (hF.2 i j trivial trivial ne)

end ChargeTree9304

namespace ThresholdSix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ThresholdFive (UC UC_le UC_gate)

def gv (g : Gate) (W : List BF) : BF :=
  fun x => g.op.eval (g.inputs.map fun i => (W.getD i zF) x)

def wiresF : List Gate → List BF → List BF
  | [], W => W
  | g :: gs, W => wiresF gs (W ++ [gv g W])

theorem getD_map_x (W : List BF) (i : ℕ) (x : Fin 6 → Bool) :
    (W.map fun w => w x).getD i false = (W.getD i zF) x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> rfl

theorem wires_eq (x : Fin 6 → Bool) : ∀ (gs : List Gate) (W : List BF),
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (W.map fun w => w x) = (wiresF gs W).map fun w => w x
  | [], W => rfl
  | g :: gs, W => by
    simp only [List.foldl_cons, wiresF]
    rw [← wires_eq x gs (W ++ [gv g W])]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, gv, getD_map_x]

theorem getD_mem (W : List BF) (i : ℕ) : W.getD i zF ∈ W ∨ W.getD i zF = zF := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : W[i]? with _ | a
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

def oneF : BF := fun _ => true
def Ready (S : BF → Prop) (w : BF) := w=zF ∨ w=oneF ∨ S w

theorem monoForm (g : Gate) (W : List BF) (op : g.op = GateOp.and ∨ g.op = GateOp.or)
    (arity : g.inputs.length≤2) (S : BF → Prop) (available : ∀ w∈W, Ready S w) :
    Ready S (gv g W) ∨ ∃ k a b, MonoA k ∧ S a ∧ S b ∧ gv g W=gF k a b := by
  have get (i : ℕ) : Ready S (W.getD i zF) :=
    (getD_mem W i).elim (available _) Or.inl
  have binary (k : Fin 4) (hk : MonoA k) (a b : BF) (h : gv g W=gF k a b)
      (ha : Ready S a) (hb : Ready S b) :
      Ready S (gv g W) ∨ ∃ k a b, MonoA k ∧ S a ∧ S b ∧ gv g W=gF k a b := by
    rcases mono_cases k hk with rfl|rfl <;> rw [h]
    · rcases ha with rfl|rfl|aS
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl hb
      · rcases hb with rfl|rfl|bS
        · exact Or.inl (Or.inl (funext fun x => Bool.and_false _))
        · exact Or.inl (Or.inr (Or.inr (by simpa [gF_and,oneF] using aS)))
        · exact Or.inr ⟨0,a,b,hk,aS,bS,rfl⟩
    · rcases ha with rfl|rfl|aS
      · exact Or.inl hb
      · exact Or.inl (Or.inr (Or.inl rfl))
      · rcases hb with rfl|rfl|bS
        · exact Or.inl (Or.inr (Or.inr (by simpa [gF_or,zF] using aS)))
        · exact Or.inl (Or.inr (Or.inl (funext fun x => Bool.or_true _)))
        · exact Or.inr ⟨1,a,b,hk,aS,bS,rfl⟩
  rcases g with ⟨operation,ins⟩
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨l, rest⟩⟩⟩
  · rcases op with rfl|rfl
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inl rfl)
  · rcases op with rfl|rfl <;> apply Or.inl <;> convert get i using 1 <;> congr 1 <;> funext x <;> simp [gv,GateOp.eval]
  · rcases op with rfl|rfl
    · exact binary 0 (by simp [MonoA] : MonoA 0) _ _ (by funext x; simp [gv,GateOp.eval,gF_and]) (get i) (get j)
    · exact binary 1 (by simp [MonoA] : MonoA 1) _ _ (by funext x; simp [gv,GateOp.eval,gF_or]) (get i) (get j)
  · simp at arity

theorem circuitRun (gs : List Gate) (o : ℕ) (mono : ∀ g∈gs,
    (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) (S : BF → Prop)
    (W : List BF) (stored : ∀ w∈W, Ready S w) :
    Ready (UC gF MonoA gs.length S) ((wiresF gs W).getD o zF) := by
  induction gs generalizing S W with
  | nil => exact (getD_mem W o).elim (stored _) Or.inl
  | cons g gs ih =>
    have tail := fun f (hf : f∈gs) => mono f (List.mem_cons_of_mem _ hf)
    obtain ⟨op,arity⟩ := mono g (by simp)
    rcases monoForm g W op arity S stored with free|⟨k,a,b,hk,ha,hb,eq⟩
    · have prev := ih tail S (W++[gv g W]) (by
        intro w hw
        rcases List.mem_append.mp hw with left|right
        · exact stored _ left
        · simpa using (List.mem_singleton.mp right ▸ free : Ready S w))
      rcases prev with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (UC_le (by simp) h))
    · let A (w : BF) := w=gF k a b ∨ S w
      have prev := ih tail A (W++[gv g W]) (by
        intro w hw
        rcases List.mem_append.mp hw with left|right
        · exact (stored w left).imp id (fun q => q.imp id Or.inr)
        · obtain rfl := List.mem_singleton.mp right
          exact Or.inr (Or.inr (Or.inl eq)))
      rcases prev with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (UC_gate k a b hk ha hb h))

theorem monoToRun {C : Circuit} (mono : Monotone2 C) (F : BF) (hF : ThrL (fun _ => True) F)
    (acts : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=F x) :
    ∃ t, t≤C.size ∧ ∃ ws, (∀ w∈ws, ∃ i, w=var i) ∧ MR [F] t ws := by
  have same : (wiresF C.gates (List.ofFn var)).getD C.output zF=F := by
    funext x
    rw [←acts x,←getD_map_x,←wires_eq]
    simp only [Circuit.eval,Circuit.wires,List.map_ofFn]
    rfl
  have h := circuitRun C.gates C.output mono (fun w => ∃ i, w=var i) (List.ofFn var) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact Or.inr (Or.inr ⟨i,rfl⟩))
  rw [same] at h
  rcases h with hz|hu|real
  · exact False.elim (thr_ne_zero hF hz)
  · have bad := hF.1 0 trivial
    rw [hu] at bad
    contradiction
  · exact to_run hF real

end ThresholdSix

namespace ThresholdSix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ThresholdFive (TR UC_le singleInput pairInput)

theorem noTwelveRun : ∀ (s : ℕ) (y0 : BF) (yt : List BF) (ws : List BF), MR (y0 :: yt) s ws →
    (∀ w ∈ ws, ∃ i, w = var i) → s + yt.length ≤ 12 →
    ThrL (fun _ => True) (outF (y0 :: yt)) → False := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro y0 yt ws h hw hs hF
    have hlen := TR.len h
    obtain ⟨idx, rfl⟩ := vars_list ws hw
    have hpres : ∀ i, i ∈ idx := by
      intro i
      by_contra hi
      obtain ⟨j, hj, -⟩ := ex_third i i
      have hd := TRF_det h (pairInput i j) (singleInput j) (by
        intro w hw'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
        have : m ≠ i := fun e => hi (e ▸ hm)
        simp [var, pairInput, singleInput, this])
      have h2 := outF_congr _ _ _ hd
      rw [hF.1 j trivial, hF.2 i j trivial trivial (Ne.symm hj)] at h2
      exact Bool.noConfusion h2
    simp only [List.length_map, List.length_cons] at hlen
    by_cases hall : ∀ i, 2 ≤ idx.count i
    · exact ChargeTree9304.manyLeaves (outF (y0::yt)) hF idx (s+yt.length) (complete_run y0 yt h) hall hs
    · obtain ⟨x, hx⟩ := not_forall.1 hall
      have hx1 : idx.count x = 1 := by
        have := List.count_pos_iff.2 (hpres x)
        omega
      have hp : (idx.map var).Perm (var x :: (idx.erase x).map var) :=
        (List.perm_cons_erase (hpres x)).map var
      have hnx : x ∉ idx.erase x := by
        intro hm
        have := List.count_pos_iff.2 hm
        rw [List.count_erase_self] at this
        omega
      have hinv : ∀ w ∈ (idx.erase x).map var, InvX x w := by
        intro w hw'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
        exact InvX_var fun e => hnx (e ▸ hm)
      have hsu := SU x y0 yt hF s _ (TR.perm hp h) hinv
      unfold SUc at hsu
      rcases hsu with ⟨hA1, hA2⟩ | ⟨c, h0, ys', s', hs', hl, hthr, hrun⟩
      · have hno : otop x ∉ (idx.erase x).map var := by
          intro hm
          obtain ⟨m, -, he⟩ := List.mem_map.1 hm
          obtain ⟨j, hj1, hj2⟩ := ex_third m x
          have h5 := congrFun he (singleInput j)
          have h6 : var m (singleInput j) = false := by simp [var, singleInput, Ne.symm hj1]
          have h7 : otop x (singleInput j) = true := by
            simp only [otop, decide_eq_true_eq]
            exact ⟨j, hj2, by simp [singleInput]⟩
          rw [h6, h7] at h5
          exact Bool.noConfusion h5
        simp only [hno, ite_false] at hA1 hA2
        have h6 := hA2 (fun w => w = otop x ∨ ∃ j, w = var (x.succAbove j)) (by
          intro w hw'
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
          have hmx : m ≠ x := fun e => hnx (e ▸ hm)
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hmx
          exact Or.inr ⟨j, by rw [hj]⟩) (Or.inl rfl)
        have h7 := top_elim (otop x) _ (fun w => ∃ j, w = var (x.succAbove j)) _ (by
          rintro w ⟨j, rfl⟩ p hp'
          simp only [otop, decide_eq_true_eq]
          exact ⟨x.succAbove j, Fin.succAbove_ne x j, hp'⟩) (by
          intro he
          have h8 := (thr_rst hF x).1 0
          rw [he] at h8
          have h9 : otop x (singleInput (x.succAbove 0)) = true := by
            simp only [otop, decide_eq_true_eq]
            exact ⟨x.succAbove 0, Fin.succAbove_ne x 0, by simp [singleInput]⟩
          rw [h9] at h8
          exact Bool.noConfusion h8) h6
        exact fiveRestriction x.succAbove Fin.succAbove_right_injective _ (thr_rst hF x).1 (thr_rst hF x).2
          (UC_le (by omega) h7)
      · refine ih s' (by omega) h0 ys' _ hrun ?_ (by omega) hthr
        intro w hw'
        rcases List.mem_append.1 hw' with hw' | hw'
        · exact ⟨x, List.eq_of_mem_replicate hw'⟩
        · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hw'
          exact ⟨m, rfl⟩

theorem threshold13 {C : Circuit} (mono : Monotone2 C) (acts : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=decide (Crown9304.two x)) : 13≤C.size := by
  let F : BF := fun x => decide (Crown9304.two x)
  have thr : ThrL (fun _ => True) F := by
    refine ⟨?_,?_⟩
    · exact (show ∀ i : Fin 6, True → F (singleInput i)=false by decide)
    · exact (show ∀ i j : Fin 6, True → True → i≠j → F (pairInput i j)=true by decide)
  obtain ⟨s,sz,ws,hw,run⟩ := monoToRun mono F thr acts
  by_contra! short
  apply noTwelveRun s F [] ws run hw (by simp; omega)
  have eq : outF [F] = F := funext fun x => by simp [outF]
  rw [eq]
  exact thr

end ThresholdSix

end PEqualNP.Outside.L_meta_18830_not.LibrarySix

namespace PEqualNP.Outside.L_meta_18830_not.Rewrites
open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

def redirect (D : Finset ℕ) (r : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w ∈ D then r w else w

def substGate (D : Finset ℕ) (r : ℕ → ℕ) (g : Gates) : Gates := fun w =>
  ((g w).1, redirect D r (g w).2.1, redirect D r (g w).2.2)

theorem redirect_le {D : Finset ℕ} {r : ℕ → ℕ}
    (hr : ∀ d ∈ D, r d < d) (w : ℕ) : redirect D r w ≤ w := by
  by_cases h : w ∈ D
  · simpa [redirect, h] using (hr w h).le
  · simp [redirect, h]

theorem subst_good {H S D g r} (hg : Good H S g)
    (hr : ∀ d ∈ D, r d < d) : Good H (S \ D) (substGate D r g) := by
  intro w hw
  obtain ⟨hH, h₁, h₂⟩ := hg w (Finset.mem_sdiff.mp hw).1
  exact ⟨hH, (redirect_le hr _).trans_lt h₁, (redirect_le hr _).trans_lt h₂⟩

theorem eval_subst_rel {H S D g r} {x : ℕ → Bool} {R : Bool → Bool → Prop}
    (hg : Good H S g) (hr : ∀ d ∈ D, r d < d ∧ r d ∉ D)
    (hRefl : ∀ a, R a a)
    (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (hBin : ∀ op {a a' b b'}, R a a' → R b b' → R (bin op a b) (bin op a' b'))
    (hAlias : ∀ d ∈ D, R (val S g x d) (val S g x (r d))) (w : ℕ) :
    R (val S g x w) (val (S \ D) (substGate D r g) x (redirect D r w)) := by
  have hgood := subst_good hg (fun d hd => (hr d hd).1)
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hd : w ∈ D
    · obtain ⟨hlt, hret⟩ := hr w hd
      have h := ih (r w) hlt
      simp only [redirect, ite_eq_left hd, ite_eq_right hret] at h ⊢
      exact hTrans (hAlias w hd) h
    simp only [redirect, ite_eq_right hd]
    by_cases hw : w ∈ S
    · rw [vin hg hw, vin hgood (Finset.mem_sdiff.mpr ⟨hw, hd⟩)]
      exact hBin (g w).1 (ih _ (hg w hw).2.1) (ih _ (hg w hw).2.2)
    · rw [vout hw, vout (fun h => hw (Finset.mem_sdiff.mp h).1)]
      exact hRefl _

theorem bin_mono (op : Bool) {a a' b b' : Bool} (ha : a ≤ a') (hb : b ≤ b') :
    bin op a b ≤ bin op a' b' := by
  cases op <;> cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [bin]

theorem eval_subst_eq {H S D g r} {x : ℕ → Bool}
    (hg : Good H S g) (hr : ∀ d ∈ D, r d < d ∧ r d ∉ D)
    (hAlias : ∀ d ∈ D, val S g x d = val S g x (r d)) (w : ℕ) :
    val (S \ D) (substGate D r g) x (redirect D r w) = val S g x w :=
  (eval_subst_rel hg hr (R := Eq) (fun _ => rfl) Eq.trans
    (fun op {_ _ _ _} ha hb => congrArg₂ (bin op) ha hb) hAlias w).symm

theorem eval_subst_le {H S D g r} {x : ℕ → Bool}
    (hg : Good H S g) (hr : ∀ d ∈ D, r d < d ∧ r d ∉ D)
    (hAlias : ∀ d ∈ D, val S g x d ≤ val S g x (r d)) (w : ℕ) :
    val S g x w ≤ val (S \ D) (substGate D r g) x (redirect D r w) :=
  eval_subst_rel hg hr (R := (· ≤ ·)) (fun _ => le_rfl) le_trans bin_mono hAlias w

theorem eval_subst_ge {H S D g r} {x : ℕ → Bool}
    (hg : Good H S g) (hr : ∀ d ∈ D, r d < d ∧ r d ∉ D)
    (hAlias : ∀ d ∈ D, val S g x (r d) ≤ val S g x d) (w : ℕ) :
    val (S \ D) (substGate D r g) x (redirect D r w) ≤ val S g x w :=
  eval_subst_rel hg hr (R := (· ≥ ·)) (fun _ => le_rfl)
    (fun h₁ h₂ => h₂.trans h₁) (fun op => bin_mono op) hAlias w

def chase (D : Finset ℕ) (r : ℕ → ℕ) (hr : ∀ d ∈ D, r d < d) (w : ℕ) : ℕ :=
  if h : w ∈ D then
    have := hr w h
    chase D r hr (r w)
  else w
termination_by w

theorem chase_retained {D r} (hr : ∀ d ∈ D, r d < d) (w : ℕ) :
    chase D r hr w ∉ D := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ D
    · rw [chase, dite_eq_left hw]
      exact ih _ (hr _ hw)
    · rw [chase, dite_eq_right hw]
      exact hw

theorem chase_le {D r} (hr : ∀ d ∈ D, r d < d) (w : ℕ) : chase D r hr w ≤ w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ D
    · rw [chase, dite_eq_left hw]
      exact (ih _ (hr _ hw)).trans (hr _ hw).le
    · rw [chase, dite_eq_right hw]

theorem chase_lt {D r} (hr : ∀ d ∈ D, r d < d) {w : ℕ} (hw : w ∈ D) :
    chase D r hr w < w := by
  rw [chase, dite_eq_left hw]
  exact (chase_le hr _).trans_lt (hr _ hw)

theorem redirect_chase {D r} (hr : ∀ d ∈ D, r d < d) (w : ℕ) :
    redirect D (chase D r hr) w = chase D r hr w := by
  by_cases hw : w ∈ D
  · simp [redirect, hw]
  · rw [redirect, ite_eq_right hw, chase, dite_eq_right hw]

theorem chase_good {H S D g r} (hg : Good H S g) (hr : ∀ d ∈ D, r d < d) :
    Good H (S \ D) (substGate D (chase D r hr) g) :=
  subst_good hg (fun _ hd => chase_lt hr hd)

theorem eval_chase_eq {H S D g r} {x : ℕ → Bool} (hg : Good H S g)
    (hr : ∀ d ∈ D, r d < d)
    (hAlias : ∀ d ∈ D, val S g x d = val S g x (r d)) (w : ℕ) :
    val (S \ D) (substGate D (chase D r hr) g) x (chase D r hr w) = val S g x w := by
  have hSame (d : ℕ) : val S g x d = val S g x (chase D r hr d) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd : d ∈ D
      · rw [chase, dite_eq_left hd, hAlias d hd]
        exact ih _ (hr _ hd)
      · rw [chase, dite_eq_right hd]
  simpa only [redirect_chase] using
    eval_subst_eq hg (fun d hd => ⟨chase_lt hr hd, chase_retained hr d⟩)
      (fun d _ => hSame d) w

theorem eval_chase_eq_of_constant_or_alias {H S D g r} {x : ℕ → Bool}
    (hg : Good H S g) (hr : ∀ d ∈ D, r d < d)
    (h : ∀ d ∈ D, (r d ∉ S ∧ val S g x d = x (r d)) ∨
      val S g x d = val S g x (r d)) (w : ℕ) :
    val (S \ D) (substGate D (chase D r hr) g) x (chase D r hr w) = val S g x w := by
  apply eval_chase_eq hg hr _ w
  intro d hd
  rcases h d hd with ⟨hfree, hval⟩ | hval
  · exact hval.trans (vout hfree).symm
  · exact hval

theorem eval_congr_inputs {H S g} {x y : ℕ → Bool} (hg : Good H S g)
    (hxy : ∀ w ∉ S, x w = y w) (w : ℕ) : val S g x w = val S g y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ S
    · rw [vin hg hw, vin hg hw, ih _ (hg w hw).2.1, ih _ (hg w hw).2.2]
    · rw [vout hw, vout hw, hxy w hw]

theorem eval_mono_inputs {H S g} {x y : ℕ → Bool} (hg : Good H S g)
    (hxy : ∀ w ∉ S, x w ≤ y w) (w : ℕ) : val S g x w ≤ val S g y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ S
    · rw [vin hg hw, vin hg hw]
      exact bin_mono _ (ih _ (hg w hw).2.1) (ih _ (hg w hw).2.2)
    · rw [vout hw, vout hw]
      exact hxy w hw

def rerouteGate (g : Gates) (t b : ℕ) : Gates := fun w =>
  ((g w).1, nrAlias t b (g w).2.1, nrAlias t b (g w).2.2)

private theorem redirect_singleton (t b w : ℕ) :
    redirect {t} (fun _ => b) w = nrAlias t b w := by
  simp [redirect, nrAlias]

private theorem substGate_singleton (g : Gates) (t b : ℕ) :
    substGate {t} (fun _ => b) g = rerouteGate g t b := by
  funext w
  simp [substGate, rerouteGate, redirect_singleton]

private theorem singleton_alias {t b : ℕ} (hb : b < t) :
    ∀ d ∈ ({t} : Finset ℕ), (fun _ : ℕ => b) d < d ∧ b ∉ ({t} : Finset ℕ) := by
  intro d hd
  simpa only [Finset.mem_singleton.mp hd, Finset.mem_singleton] using And.intro hb hb.ne

theorem reroute_good {H S g t b} (hg : Good H S g) (hb : b < t) :
    Good H (S.erase t) (rerouteGate g t b) := by
  simpa [Finset.sdiff_singleton_eq_erase, substGate_singleton] using
    (subst_good (D := {t}) (r := fun _ => b) hg
      (fun d hd => (singleton_alias hb d hd).1))

theorem eval_reroute_eq {H S g t b} {x : ℕ → Bool}
    (hg : Good H S g) (hb : b < t) (he : val S g x t = val S g x b) (w : ℕ) :
    val (S.erase t) (rerouteGate g t b) x (nrAlias t b w) = val S g x w := by
  simpa [Finset.sdiff_singleton_eq_erase, substGate_singleton, redirect_singleton] using
    (eval_subst_eq (D := {t}) (r := fun _ => b) hg (singleton_alias hb)
      (fun d hd => Finset.mem_singleton.mp hd ▸ he) w)

theorem eval_reroute_le {H S g t b} {x : ℕ → Bool}
    (hg : Good H S g) (hb : b < t) (he : val S g x t ≤ val S g x b) (w : ℕ) :
    val S g x w ≤ val (S.erase t) (rerouteGate g t b) x (nrAlias t b w) := by
  simpa [Finset.sdiff_singleton_eq_erase, substGate_singleton, redirect_singleton] using
    (eval_subst_le (D := {t}) (r := fun _ => b) hg (singleton_alias hb)
      (fun d hd => Finset.mem_singleton.mp hd ▸ he) w)

theorem eval_reroute_ge {H S g t b} {x : ℕ → Bool}
    (hg : Good H S g) (hb : b < t) (he : val S g x b ≤ val S g x t) (w : ℕ) :
    val (S.erase t) (rerouteGate g t b) x (nrAlias t b w) ≤ val S g x w := by
  simpa [Finset.sdiff_singleton_eq_erase, substGate_singleton, redirect_singleton] using
    (eval_subst_ge (D := {t}) (r := fun _ => b) hg (singleton_alias hb)
      (fun d hd => Finset.mem_singleton.mp hd ▸ he) w)

inductive Depends (S : Finset ℕ) (g : Gates) (a : ℕ) : ℕ → Prop
  | self : Depends S g a a
  | left {w} : w ∈ S → Depends S g a (g w).2.1 → Depends S g a w
  | right {w} : w ∈ S → Depends S g a (g w).2.2 → Depends S g a w

theorem Depends.trans {S g a b w} (hab : Depends S g a b) (hbw : Depends S g b w) :
    Depends S g a w := by
  induction hbw with
  | self => exact hab
  | left hw _ ih => exact .left hw ih
  | right hw _ ih => exact .right hw ih

theorem Depends.le {H S g a w} (hg : Good H S g) (h : Depends S g a w) : a ≤ w := by
  induction h with
  | self => exact le_rfl
  | left hw _ ih => exact ih.trans (hg _ hw).2.1.le
  | right hw _ ih => exact ih.trans (hg _ hw).2.2.le

theorem Depends.subst {S D g r a w} (hr : ∀ d ∈ D, Depends S g (r d) d)
    (h : Depends (S \ D) (substGate D r g) a w) : Depends S g a w := by
  have hwire (v : ℕ) : Depends S g (redirect D r v) v := by
    by_cases hv : v ∈ D
    · simpa [redirect, hv] using hr v hv
    · simp only [redirect, ite_eq_right hv]
      exact .self
  induction h with
  | self => exact .self
  | left hw _ ih => exact .left (Finset.mem_sdiff.mp hw).1 (ih.trans (hwire _))
  | right hw _ ih => exact .right (Finset.mem_sdiff.mp hw).1 (ih.trans (hwire _))

theorem Depends.reroute {S g a w t b} (hb : Depends S g b t)
    (h : Depends (S.erase t) (rerouteGate g t b) a w) : Depends S g a w := by
  have h' : Depends (S \ {t}) (substGate {t} (fun _ => b) g) a w := by
    simpa only [Finset.sdiff_singleton_eq_erase, substGate_singleton] using h
  exact h'.subst (fun d hd => Finset.mem_singleton.mp hd ▸ hb)

theorem card_subst {S D : Finset ℕ} (hD : D ⊆ S) :
    (S \ D).card = S.card - D.card := Finset.card_sdiff_of_subset hD

theorem eval_reroute_outside {H S g t b} {x : ℕ → Bool}
    (hg : Good H S g) (hb : b < t) (w : ℕ) (hn : ¬Depends S g t w) :
    val (S.erase t) (rerouteGate g t b) x w = val S g x w := by
  have hgood := reroute_good hg hb
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have hwt : w ≠ t := fun h => hn (h ▸ Depends.self)
    by_cases hw : w ∈ S
    · have h₁ : ¬Depends S g t (g w).2.1 := fun h => hn (.left hw h)
      have h₂ : ¬Depends S g t (g w).2.2 := fun h => hn (.right hw h)
      have e₁ : (g w).2.1 ≠ t := fun h => h₁ (h ▸ Depends.self)
      have e₂ : (g w).2.2 ≠ t := fun h => h₂ (h ▸ Depends.self)
      rw [vin hgood (Finset.mem_erase.mpr ⟨hwt, hw⟩), vin hg hw]
      simp only [rerouteGate, nrAlias, ite_eq_right e₁, ite_eq_right e₂]
      rw [ih _ (hg w hw).2.1 h₁, ih _ (hg w hw).2.2 h₂]
    · rw [vout hw, vout (fun h => hw (Finset.mem_of_mem_erase h))]

theorem eval_congr_ancestors {H S g} {x y : ℕ → Bool} (hg : Good H S g) (w : ℕ)
    (hxy : ∀ a ∉ S, Depends S g a w → x a = y a) : val S g x w = val S g y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ S
    · rw [vin hg hw, vin hg hw]
      rw [ih _ (hg w hw).2.1 (fun a ha hp => hxy a ha (.left hw hp))]
      rw [ih _ (hg w hw).2.2 (fun a ha hp => hxy a ha (.right hw hp))]
    · rw [vout hw, vout hw, hxy w hw .self]

theorem eval_subst_outside {H S D g r} {x : ℕ → Bool}
    (hg : Good H S g) (hr : ∀ d ∈ D, r d < d) (w : ℕ)
    (hn : ∀ d ∈ D, ¬Depends S g d w) : val (S \ D) (substGate D r g) x w = val S g x w := by
  have hgood := subst_good hg hr
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have hwd : w ∉ D := fun hw => hn w hw .self
    by_cases hw : w ∈ S
    · have h₁ d (hd : d ∈ D) : ¬Depends S g d (g w).2.1 := fun h => hn d hd (.left hw h)
      have h₂ d (hd : d ∈ D) : ¬Depends S g d (g w).2.2 := fun h => hn d hd (.right hw h)
      have e₁ : (g w).2.1 ∉ D := fun hd => h₁ _ hd .self
      have e₂ : (g w).2.2 ∉ D := fun hd => h₂ _ hd .self
      rw [vin hgood (Finset.mem_sdiff.mpr ⟨hw, hwd⟩), vin hg hw]
      simp only [substGate, redirect, ite_eq_right e₁, ite_eq_right e₂]
      rw [ih _ (hg w hw).2.1 h₁, ih _ (hg w hw).2.2 h₂]
    · rw [vout hw, vout (fun h => hw (Finset.mem_sdiff.mp h).1)]

theorem eval_congr_readers {H S g} {x y : ℕ → Bool} {I T : Finset ℕ}
    (hg : Good H S g) (hxy : ∀ a ∉ S, a ∉ I → x a = y a)
    (hReaders : ∀ t ∈ S, (g t).2.1 ∈ I ∨ (g t).2.2 ∈ I → t ∈ T)
    (hT : ∀ t ∈ T, val S g x t = val S g y t)
    (w : ℕ) (hwI : w ∉ I) : val S g x w = val S g y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hwT : w ∈ T
    · exact hT w hwT
    by_cases hw : w ∈ S
    · have ha : (g w).2.1 ∉ I := fun h => hwT (hReaders w hw (.inl h))
      have hb : (g w).2.2 ∉ I := fun h => hwT (hReaders w hw (.inr h))
      rw [vin hg hw, vin hg hw, ih _ (hg w hw).2.1 ha, ih _ (hg w hw).2.2 hb]
    · rw [vout hw, vout hw, hxy w hw hwI]

theorem eval_congr_unique_reader {H S g a t} {x y : ℕ → Bool}
    (hg : Good H S g) (hxy : ∀ w ∉ S, w ≠ a → x w = y w)
    (hReader : ∀ w ∈ S, crReads g w a → w = t)
    (ht : val S g x t = val S g y t)
    (w : ℕ) (hwa : w ≠ a) : val S g x w = val S g y w := by
  apply eval_congr_readers (I := {a}) (T := {t}) hg
  · simpa using hxy
  · simpa [crReads] using hReader
  · simpa using ht
  · simpa using hwa

end PEqualNP.Outside.L_meta_18830_not.Rewrites

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

abbrev Input := Fin 8
abbrev raw (i : Input) : ℕ := i.val + 2

def seed (A : Finset Input) (w : ℕ) : Bool :=
  decide (w = 0 ∨ ∃ i ∈ A, raw i = w)

abbrev run (S : Finset ℕ) (g : Gates) (A : Finset Input) (w : ℕ) : Bool :=
  val S g (seed A) w

abbrev left (g : Gates) (w : ℕ) : ℕ := (g w).2.1
abbrev right (g : Gates) (w : ℕ) : ℕ := (g w).2.2
abbrev isAnd (g : Gates) (w : ℕ) : Bool := (g w).1

def reads (g : Gates) (w r : ℕ) : Prop := left g w = r ∨ right g w = r

instance (g : Gates) (w r : ℕ) : Decidable (reads g w r) :=
  inferInstanceAs (Decidable (_ ∨ _))

def readers (S : Finset ℕ) (g : Gates) (r : ℕ) : Finset ℕ := S.filter (fun w => reads g w r)

@[simp] theorem mem_readers {S : Finset ℕ} {g : Gates} {r w : ℕ} :
    w ∈ readers S g r ↔ w ∈ S ∧ reads g w r := Finset.mem_filter

theorem raw_injective : Function.Injective raw := by
  intro i j h
  apply Fin.ext
  dsimp [raw] at h
  omega

@[simp] theorem seed_zero (A : Finset Input) : seed A 0 = true := by simp [seed]

@[simp] theorem seed_one (A : Finset Input) : seed A 1 = false := by
  simp [seed, raw]

@[simp] theorem seed_raw (A : Finset Input) (i : Input) : seed A (raw i) = decide (i ∈ A) := by
  dsimp [seed]
  rw [decide_eq_decide]
  constructor
  · rintro (h | ⟨j, hj, e⟩)
    · dsimp [raw] at h
      omega
    · exact raw_injective e ▸ hj
  · exact fun hi => Or.inr ⟨i, hi, rfl⟩

@[simp] theorem run_raw {S : Finset ℕ} {g : Gates} (hg : Good 10 S g)
    (A : Finset Input) (i : Input) : run S g A (raw i) = decide (i ∈ A) := by
  have h : raw i ∉ S := fun hi => by have := (hg _ hi).1; have := i.isLt; dsimp [raw] at *; omega
  simpa only [run, seed_raw] using (vout (g := g) (x := seed A) h)

@[simp] theorem run_zero {S : Finset ℕ} {g : Gates} (hg : Good 10 S g)
    (A : Finset Input) : run S g A 0 = true := by
  simpa only [run, seed_zero] using
    (vout (g := g) (x := seed A) (show 0 ∉ S from fun h => by have := (hg 0 h).1; omega))

@[simp] theorem run_one {S : Finset ℕ} {g : Gates} (hg : Good 10 S g)
    (A : Finset Input) : run S g A 1 = false := by
  simpa only [run, seed_one] using
    (vout (g := g) (x := seed A) (show 1 ∉ S from fun h => by have := (hg 1 h).1; omega))

def fixedValue (S : Finset ℕ) (w : ℕ) : Prop := w ∉ S ∧ ¬ ∃ i : Input, raw i = w

theorem run_fixed {S : Finset ℕ} {g : Gates} (A : Finset Input) {w : ℕ}
    (hf : fixedValue S w) : run S g A w = decide (w = 0) := by
  unfold run
  rw [vout hf.1]
  simp [seed, show ¬ ∃ i ∈ A, raw i = w from fun ⟨i, _, h⟩ => hf.2 ⟨i, h⟩]

theorem seed_mono {A B : Finset Input} (h : A ⊆ B) (w : ℕ) : seed A w ≤ seed B w := by
  unfold seed
  have himp : (w = 0 ∨ ∃ i ∈ A, raw i = w) → (w = 0 ∨ ∃ i ∈ B, raw i = w) :=
    fun k => k.imp_right (fun ⟨i, hi, eq⟩ => ⟨i, h hi, eq⟩)
  by_cases ha : w = 0 ∨ ∃ i ∈ A, raw i = w
  · simp [ha, himp ha]
  · simp [ha]

theorem run_mono {S : Finset ℕ} {g : Gates} (hg : Good 10 S g)
    {A B : Finset Input} (h : A ⊆ B) (w : ℕ) : run S g A w ≤ run S g B w :=
  ioMono hg (seed_mono h) w

def support (S : Finset ℕ) (g : Gates) (w : ℕ) : Finset Input :=
  Finset.univ.filter (fun i => run S g {i} w = true)

@[simp] theorem mem_support {S : Finset ℕ} {g : Gates} {w : ℕ} {i : Input} :
    i ∈ support S g w ↔ run S g {i} w = true := by simp [support]

theorem support_iff_false {S : Finset ℕ} {g : Gates} {w : ℕ} {i : Input} :
    i ∉ support S g w ↔ run S g {i} w = false := by simp

@[simp] theorem support_raw {S : Finset ℕ} {g : Gates} (hg : Good 10 S g) (i : Input) :
    support S g (raw i) = {i} := by
  ext j
  simp [run_raw hg, eq_comm]

theorem run_gate {S : Finset ℕ} {g : Gates} (hg : Good 10 S g)
    {w : ℕ} (hw : w ∈ S) (A : Finset Input) :
    run S g A w = bin (isAnd g w) (run S g A (left g w)) (run S g A (right g w)) :=
  vin hg hw

theorem support_and {S : Finset ℕ} {g : Gates} (hg : Good 10 S g)
    {w : ℕ} (hw : w ∈ S) (ha : isAnd g w = true) :
    support S g w = support S g (left g w) ∩ support S g (right g w) := by
  ext i
  rw [mem_support, Finset.mem_inter, mem_support, mem_support, run_gate hg hw]
  simp [bin, ha]

theorem support_or {S : Finset ℕ} {g : Gates} (hg : Good 10 S g)
    {w : ℕ} (hw : w ∈ S) (ha : isAnd g w = false) :
    support S g w = support S g (left g w) ∪ support S g (right g w) := by
  ext i
  rw [mem_support, Finset.mem_union, mem_support, mem_support, run_gate hg hw]
  simp [bin, ha]

def solves (S : Finset ℕ) (g : Gates) (o : ℕ) (I : Finset Input) : Prop :=
  (∀ i ∈ I, run S g {i} o = false) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → run S g {i, j} o = true

theorem solves_empty {S : Finset ℕ} {g : Gates} {o : ℕ} {I : Finset Input}
    (hg : Good 10 S g) (h : solves S g o I) (hi : I.Nonempty) : run S g ∅ o = false := by
  obtain ⟨i, hi⟩ := hi
  have hmono := run_mono hg (Finset.empty_subset {i}) o
  rw [h.1 i hi] at hmono
  cases hval : run S g ∅ o
  · rfl
  · rw [hval] at hmono
    have hn : ¬ ((true : Bool) ≤ false) := by decide +kernel
    exact False.elim (hn hmono)

theorem solves_dark {S : Finset ℕ} {g : Gates} {o : ℕ} (h : solves S g o Finset.univ) :
    support S g o = ∅ := by
  ext i
  simp [h.1 i (Finset.mem_univ i)]

theorem bin_for_read {S : Finset ℕ} {g : Gates} (hg : Good 10 S g)
    {w r : ℕ} (hw : w ∈ S) (h : reads g w r) (A : Finset Input) :
    ∃ t < w, (left g w = r ∧ right g w = t ∨ left g w = t ∧ right g w = r) ∧
      run S g A w = bin (isAnd g w) (run S g A r) (run S g A t) := by
  rcases h with h | h
  · refine ⟨right g w, (hg w hw).2.2, Or.inl ⟨h,rfl⟩, ?_⟩
    rw [run_gate hg hw, ← h]
  · refine ⟨left g w, (hg w hw).2.1, Or.inr ⟨rfl,h⟩, ?_⟩
    rw [run_gate hg hw, ← h]
    cases isAnd g w <;> simp [bin, Bool.and_comm, Bool.or_comm]

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not.Transport

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

abbrev two {n : ℕ} (x : Fin n → Bool) := ∃ i j : Fin n, i ≠ j ∧ x i = true ∧ x j = true

def bits {n : ℕ} (x : Fin n → Bool) (w : ℕ) : Bool :=
  if w = 0 then true else if h : 2 ≤ w ∧ w-2 < n then x ⟨w-2,h.2⟩ else false

def Thr (S : Finset ℕ) (g : Gates) (o n : ℕ) : Prop :=
  ∀ x : Fin n → Bool, val S g (bits x) o = decide (two x)

@[simp] theorem bits_zero {n} (x : Fin n → Bool) : bits x 0 = true := by simp [bits]
@[simp] theorem bits_one {n} (x : Fin n → Bool) : bits x 1 = false := by simp [bits]
@[simp] theorem bits_raw {n} (x : Fin n → Bool) (i : Fin n) : bits x (i.val+2) = x i := by
  simp [bits,i.isLt]

theorem bits_extra {n} (x : Fin n → Bool) {w : ℕ} (hw : n+2 ≤ w) : bits x w = false := by
  unfold bits
  split_ifs <;> first | rfl | omega

theorem two_iff_count {n} (x : Fin n → Bool) :
    two x ↔ 1 < (List.ofFn x).count true := by
  rw [List.count_ofFn,Finset.one_lt_card_iff]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,two]
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    exact ⟨i,j,hi,hj,hij⟩
  · rintro ⟨i,j,hi,hj,hij⟩
    exact ⟨i,j,hij,hi,hj⟩

theorem thr_of_tests {n S g o} (hg : Good (n+2) S g)
    (pos : ∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → val S g (bits x) o = true)
    (neg : ∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → val S g (bits x) o = false) :
    Thr S g o n := by
  intro x
  by_cases h : two x
  · have hh := h
    obtain ⟨i,j,hij,hi,hj⟩ := hh
    have hp : (List.ofFn (ioPt i j)).count true = 2 := by
      rw [List.count_ofFn]
      have he : Finset.univ.filter (fun k => ioPt i j k = true) = {i,j} := by
        ext k
        simp [ioPt]
      rw [he]
      simp [hij]
    have hm : ∀ w, bits (ioPt i j) w ≤ bits x w := by
      intro w
      unfold bits
      split_ifs with h0 hw
      · simp
      · let k : Fin n := ⟨w-2,hw.2⟩
        change ioPt i j k ≤ x k
        by_cases hk : k = i ∨ k = j
        · have ht : x k = true := by
            rcases hk with he | he
            · simpa [he] using hi
            · simpa [he] using hj
          simp [ht]
        · simp [ioPt,hk]
      · simp
    have hv := ioMono hg hm o
    rw [pos _ hp] at hv
    rw [decide_eq_true h]
    exact le_antisymm (Bool.le_true _) hv
  · rw [decide_eq_false h]
    exact neg x (Nat.le_of_not_gt (fun hc => h ((two_iff_count x).mpr hc)))

private def fromWire (n j i : ℕ) := if i < n+j then i+2 else 1

private def fromArg (n j k : ℕ) (b : Bool) (l : List ℕ) :=
  (l[k]?.map (fromWire n j)).getD (if b then 0 else 1)

private theorem fromArgLt (n j k : ℕ) (b : Bool) (l : List ℕ) : fromArg n j k b l < n+2+j := by
  unfold fromArg
  cases l[k]? with
  | none =>
    cases b
    · change 1 < n+2+j
      omega
    · change 0 < n+2+j
      omega
  | some i => simp [fromWire]; split_ifs <;> omega

private def fromGate (n j : ℕ) (q : Gate) : Bool × ℕ × ℕ :=
  let b := match q.op with | .and => true | _ => false
  (b, fromArg n j 0 b q.inputs, fromArg n j 1 b q.inputs)

private theorem fromGateEval (n j : ℕ) (q : Gate) (V R : ℕ → Bool) (h0 : V 0 = true) (h1 : V 1 = false)
    (hv : ∀ i, V (fromWire n j i) = R i) (hop : q.op = GateOp.and ∨ q.op = GateOp.or)
    (hq : q.inputs.length ≤ 2) :
    bin (fromGate n j q).1 (V (fromGate n j q).2.1) (V (fromGate n j q).2.2) = q.op.eval (q.inputs.map R) := by
  rcases q with ⟨op,l⟩
  change op = _ ∨ op = _ at hop
  change l.length ≤ 2 at hq
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩ <;> rcases hop with rfl | rfl <;>
    simp_all [fromGate, fromArg, bin, GateOp.eval]

theorem fromCircuit {n : ℕ} {C : Circuit} (hC : Monotone2 C) :
    ∃ (S : Finset ℕ) (g : Gates) (o : ℕ), Good (n+2) S g ∧ S.card = C.size ∧
      ∀ x : Fin n → Bool, val S g (bits x) o = C.eval (List.ofFn x) := by
  let H := n+2
  let S := Finset.Ico H (H + C.gates.length)
  let g : Gates := fun w => if h : w-H < C.gates.length then fromGate n (w-H) C.gates[w-H] else (false,1,1)
  have good : Good H S g := by
    intro w hw
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hw
    have hj : w-H < C.gates.length := by omega
    simp only [g, dite_eq_left hj, fromGate]
    have h : n+2+(w-H) = w := by dsimp [H] at ha ⊢; omega
    exact ⟨ha, (fromArgLt _ _ _ _ _).trans_le h.le, (fromArgLt _ _ _ _ _).trans_le h.le⟩
  refine ⟨S, g, fromWire n C.gates.length C.output, good, by simp [S,Circuit.size], ?_⟩
  intro x
  let X := List.ofFn x
  have xl : X.length = n := by simp [X]
  have lower (w : ℕ) (hw : w < H) : val S g (bits x) w = bits x w := vout (by simp [S, not_le.mpr hw])
  have h0 : val S g (bits x) 0 = true := by rw [lower 0 (by dsimp [H]; omega),bits_zero]
  have h1 : val S g (bits x) 1 = false := by rw [lower 1 (by dsimp [H]; omega),bits_one]
  have simw : ∀ w, val S g (bits x) (fromWire n C.gates.length w) = (ioRun C.gates X).getD w false := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hin : w < n
      · have hx : w < X.length := by omega
        rw [fromWire, ite_eq_left (by omega), lower _ (by dsimp [H]; omega),
          ioInput C.gates X w hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
        simpa [X] using bits_raw x (⟨w,hin⟩ : Fin n)
      · by_cases hw : w < n+C.gates.length
        · let j := w-n
          have hj : j < C.gates.length := by dsimp [j]; omega
          have hwj : n+j = w := by dsimp [j]; omega
          have hsub : w+2-H = j := by dsimp [H,j]; omega
          have hgp : g (w+2) = fromGate n j C.gates[j] := by simp [g,hsub,hj]
          have hwm : w+2 ∈ S := by simp [S,H]; omega
          rw [fromWire, ite_eq_left hw, vin good hwm, hgp]
          have hg := ioGate C.gates X j hj
          rw [xl, hwj] at hg
          rw [hg]
          apply fromGateEval _ _ _ _ _ h0 h1 _ (by simpa using (hC _ (List.getElem_mem hj)).1) (hC _ (List.getElem_mem hj)).2
          intro i
          split_ifs with hi
          · rw [← ih i hi]
            congr 1
            simp [fromWire,show i < n+j by omega,show i < n+C.gates.length by omega]
          · simp [fromWire,show ¬ i < n+j by omega,h1]
        · rw [fromWire, ite_eq_right hw, h1, List.getD_eq_default _ _ (by rw [ioLen,xl]; omega)]
  exact simw C.output

private theorem compile {m H : ℕ} {S : Finset ℕ} {g : Gates} (hg : Good H S g)
    (pre : List Gate)
    (seed : ℕ → Bool ⊕ ℕ) (hsd : ∀ w t, seed w = .inr t → t < m+pre.length) (k : ℕ) :
    ∃ (hs : List Gate) (r : ℕ → Bool ⊕ ℕ),
      (∀ q ∈ hs, ioOK q) ∧ hs.length ≤ (S.filter (· < k)).card ∧
      (∀ w < k, ∀ t, r w = .inr t → t < m+pre.length+hs.length) ∧
      ∀ w < k, ∀ x : Fin m → Bool,
        ioRv (ioRun (pre++hs) (List.ofFn x)) (r w) =
          val S g (fun u => ioRv (ioRun pre (List.ofFn x)) (seed u)) w := by
  induction k with
  | zero => exact ⟨[], fun _ => .inl false, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨hs,r,hok,hlen,hb,he⟩ := ih
    have step : ∃ (e : List Gate) (s : Bool ⊕ ℕ), (∀ q ∈ e, ioOK q) ∧
        hs.length+e.length ≤ (S.filter (· < k+1)).card ∧
        (∀ t, s = .inr t → t < m+pre.length+hs.length+e.length) ∧
        ∀ x : Fin m → Bool, ioRv (ioRun ((pre++hs)++e) (List.ofFn x)) s =
          val S g (fun u => ioRv (ioRun pre (List.ofFn x)) (seed u)) k := by
      by_cases hk : k ∈ S
      · have ha := (hg k hk).2
        obtain ⟨e,s,h1,h2,h3,h4⟩ := ioEmit m (pre++hs) (g k).1 (r (g k).2.1) (r (g k).2.2)
        have hf : S.filter (· < k+1) = insert k (S.filter (· < k)) := by
          ext i
          by_cases heq : i = k
          · subst i; simp [hk]
          · simp only [Finset.mem_filter, Finset.mem_insert, heq, false_or]
            rw [show i < k+1 ↔ i < k by omega]
        refine ⟨e,s,h1,?_, ?_, ?_⟩
        · rw [hf,Finset.card_insert_of_notMem (by simp)]; omega
        · simpa [List.length_append,Nat.add_assoc] using
            h3 (fun t ht => by simpa [List.length_append,Nat.add_assoc] using hb _ ha.1 t ht)
              (fun t ht => by simpa [List.length_append,Nat.add_assoc] using hb _ ha.2 t ht)
        · intro x; rw [h4,he _ ha.1,he _ ha.2,vin hg hk]
      · refine ⟨[], seed k, by simp, ?_, ?_, ?_⟩
        · simp only [List.length_nil,Nat.add_zero]
          apply hlen.trans (Finset.card_le_card ?_)
          intro i hi
          obtain ⟨him,hik⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨him, by omega⟩
        · intro t ht
          have := hsd _ _ ht
          omega
        · intro x
          rw [List.append_nil,vout hk]
          cases h : seed k with
          | inl b => rfl
          | inr t => exact ioPrefix _ _ _ _ (by simpa using hsd _ _ h)
    obtain ⟨e,s,hq,hl,hr,hev⟩ := step
    refine ⟨hs++e,Function.update r k s,fun q h => (List.mem_append.mp h).elim (hok q) (hq q),
      by simpa using hl, ?_, ?_⟩
    · intro w hw t ht
      by_cases h : w = k
      · subst w; simpa [Function.update_self,List.length_append,Nat.add_assoc] using hr t (by simpa using ht)
      · rw [Function.update_of_ne h] at ht
        have := hb w (by omega) t ht
        rw [List.length_append]; omega
    · intro w hw x
      by_cases h : w = k
      · subst w; simpa [List.append_assoc] using hev x
      · rw [Function.update_of_ne h, ← he w (by omega) x, ← List.append_assoc]
        cases hmw : r w with
        | inl b => rfl
        | inr t => exact ioPrefix _ _ _ _ (by simpa [List.length_append,Nat.add_assoc] using hb w (by omega) t hmw)

private theorem compileOut {m H : ℕ} {S : Finset ℕ} {g : Gates} (hg : Good H S g) (o : ℕ)
    (pre : List Gate) (hpre : ∀ q ∈ pre, ioOK q)
    (seed : ℕ → Bool ⊕ ℕ) (hsd : ∀ w t, seed w = .inr t → t < m+pre.length)
    (F : (Fin m → Bool) → Bool)
    (hev : ∀ x, val S g (fun u => ioRv (ioRun pre (List.ofFn x)) (seed u)) o = F x)
    (hne : ∃ x y, F x ≠ F y) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ pre.length + S.card ∧
      ∀ x : Fin m → Bool, C.eval (List.ofFn x) = F x := by
  obtain ⟨qs,r,hok,len,_,h⟩ := compile hg pre seed hsd (o+1)
  have hval x := (h o (by omega) x).trans (hev x)
  cases hr : r o with
  | inl c =>
    obtain ⟨x,y,hxy⟩ := hne
    have hx : c = F x := by simpa [hr,ioRv] using hval x
    have hy : c = F y := by simpa [hr,ioRv] using hval y
    exact False.elim (hxy (hx.symm.trans hy))
  | inr t =>
    refine ⟨⟨pre++qs,t⟩, ?_, ?_, ?_⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (hpre q) (hok q)
    · simpa [Circuit.size] using Nat.add_le_add_left (len.trans (Finset.card_le_card (Finset.filter_subset _ _))) pre.length
    · intro x
      simpa [hr,ioRv,Circuit.eval,Circuit.wires,ioRun] using hval x

noncomputable def extend {m n : ℕ} (e : Fin m ↪ Fin n) (x : Fin m → Bool) (i : Fin n) : Bool := by
  classical
  exact if h : ∃ j, e j = i then x (Classical.choose h) else false

@[simp] theorem extend_apply {m n : ℕ} (e : Fin m ↪ Fin n) (x : Fin m → Bool) (i : Fin m) :
    extend e x (e i) = x i := by
  unfold extend
  rw [dite_eq_left ⟨i,rfl⟩]
  exact congrArg x (e.injective (Classical.choose_spec (show ∃ j, e j = e i from ⟨i,rfl⟩)))

theorem extend_off {m n : ℕ} (e : Fin m ↪ Fin n) (x : Fin m → Bool) {i : Fin n}
    (hi : ∀ j, e j ≠ i) : extend e x i = false := by
  unfold extend
  rw [dite_eq_right (by simpa using hi)]

def RestrictedThr {m n : ℕ} (e : Fin m ↪ Fin n) (S : Finset ℕ) (g : Gates) (o : ℕ) : Prop :=
  ∀ x : Fin m → Bool, val S g (bits (extend e x)) o = decide (two x)

theorem two_extend {m n} (e : Fin m ↪ Fin n) (x : Fin m → Bool) :
    two (extend e x) ↔ two x := by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    have hit (k : Fin n) (hk : extend e x k = true) : ∃ a, e a = k := by
      by_contra hm
      have hz := extend_off e x (by simpa using hm : ∀ a, e a ≠ k)
      simp [hz] at hk
    obtain ⟨a,rfl⟩ := hit i hi
    obtain ⟨b,rfl⟩ := hit j hj
    exact ⟨a,b,fun he => hij (congrArg e he),by simpa using hi,by simpa using hj⟩
  · rintro ⟨i,j,hij,hi,hj⟩
    exact ⟨e i,e j,fun he => hij (e.injective he),by simpa,by simpa⟩

theorem restricted_of_thr {m n S g o} (e : Fin m ↪ Fin n) (h : Thr S g o n) :
    RestrictedThr e S g o := by
  intro x
  rw [h,decide_eq_decide]
  exact two_extend e x

theorem restricted_refl {n S g o} (h : Thr S g o n) :
    RestrictedThr (Function.Embedding.refl (Fin n)) S g o :=
  restricted_of_thr _ h

private noncomputable def seedFor {m n : ℕ} (e : Fin m ↪ Fin n) (base w : ℕ) : Bool ⊕ ℕ := by
  classical
  exact if w = 0 then .inl true else
    if h : ∃ j, (e j).val + 2 = w then .inr (base + (Classical.choose h).val) else .inl false

private theorem seedFor_lt {m n : ℕ} (e : Fin m ↪ Fin n) (base : ℕ) {w t : ℕ}
    (h : seedFor e base w = .inr t) : t < base + m := by
  unfold seedFor at h
  split_ifs at h with _ hp
  cases h
  have := (Classical.choose hp).isLt
  omega

private theorem seedFor_eval {m n : ℕ} (e : Fin m ↪ Fin n) {base : ℕ}
    (L : List Bool) (x : Fin m → Bool) (hL : ∀ i : Fin m, L.getD (base+i.val) false = x i)
    (w : ℕ) : ioRv L (seedFor e base w) = bits (extend e x) w := by
  unfold seedFor
  split_ifs with h0 hp
  · subst w
    simp [ioRv]
  · have hbit : bits (extend e x) w = x (Classical.choose hp) := by
      conv_lhs => rw [← Classical.choose_spec hp]
      rw [bits_raw,extend_apply]
    rw [hbit]
    exact hL (Classical.choose hp)
  · unfold bits
    rw [ite_eq_right h0]
    split_ifs with hw
    · have hf : ∀ j, e j ≠ (⟨w-2,hw.2⟩ : Fin n) := by
        intro j h
        apply hp
        refine ⟨j,?_⟩
        have hh : (e j).val = w-2 := congrArg Fin.val h
        omega
      simp [ioRv,extend_off e x hf]
    · rfl

private theorem getD_ofFn {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (List.ofFn x).getD i.val false = x i := by
  simp [List.getD_eq_getElem?_getD]

theorem toCircuitRestricted {m n S g o} (e : Fin m ↪ Fin n) (hg : Good (n+2) S g)
    (hne : ∃ x y : Fin m → Bool, val S g (bits (extend e x)) o ≠ val S g (bits (extend e y)) o) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ S.card ∧
      ∀ x : Fin m → Bool, C.eval (List.ofFn x) = val S g (bits (extend e x)) o := by
  obtain ⟨C,hC,hsize,hval⟩ := compileOut hg o [] (by simp) (seedFor e 0)
    (fun w t ht => by simpa using seedFor_lt e 0 ht)
    (fun x : Fin m → Bool => val S g (bits (extend e x)) o)
    (fun x => by
      simp only [ioRun,List.foldl_nil]
      congr 1
      exact funext (seedFor_eval e _ x (fun i => by simp)))
    hne
  exact ⟨C,hC,by simpa only [List.length_nil,zero_add] using hsize,hval⟩

theorem toCircuit {n S g o} (hg : Good (n+2) S g)
    (hne : ∃ x y : Fin n → Bool, val S g (bits x) o ≠ val S g (bits y) o) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ S.card ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = val S g (bits x) o := by
  let e := Function.Embedding.refl (Fin n)
  have he (x : Fin n → Bool) : extend e x = x := funext (extend_apply e x)
  obtain ⟨C,hC,hsize,hval⟩ := toCircuitRestricted e hg (by simpa only [he] using hne)
  exact ⟨C,hC,hsize,by simpa only [he] using hval⟩

theorem thresholdSixRestricted {n S g o} (e : Fin 6 ↪ Fin n) (hg : Good (n+2) S g)
    (h : RestrictedThr e S g o) : 13 ≤ S.card := by
  obtain ⟨C,hC,hsize,hval⟩ := toCircuitRestricted e hg
    ⟨fun _ => false, fun _ => true, by rw [h,h]; decide⟩
  exact (PEqualNP.Outside.L_meta_18830_not.LibrarySix.ThresholdSix.threshold13 hC (fun x => (hval x).trans (h x))).trans hsize

theorem thresholdSix {S g o} (hg : Good (6+2) S g) (h : Thr S g o 6) : 13 ≤ S.card :=
  thresholdSixRestricted _ hg (restricted_refl h)

end PEqualNP.Outside.L_meta_18830_not.Transport

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown
open PEqualNP.Outside.L_meta_18830_not.Transport

private def on (x : Input → Bool) : Finset Input :=
  Finset.univ.filter (fun i => x i = true)

@[simp] private theorem mem_on {x : Input → Bool} {i : Input} : i ∈ on x ↔ x i = true := by
  simp [on]

private theorem seed_on (x : Input → Bool) : seed (on x) = bits x := by
  funext w
  by_cases h0 : w = 0
  · subst w
    simp
  · by_cases hr : ∃ i : Input, raw i = w
    · obtain ⟨i,rfl⟩ := hr
      rw [seed_raw,bits_raw]
      cases h : x i <;> simp [h]
    · have hn : ¬ (2 ≤ w ∧ w-2 < 8) := by
        intro h
        exact hr ⟨⟨w-2,h.2⟩,by dsimp [raw]; omega⟩
      simp [seed,bits,h0,hn,show ∀ i : Input, raw i ≠ w from fun i hi => hr ⟨i,hi⟩]

theorem restricted_of_solves {m S g o I} (hg : Good 10 S g) (h : solves S g o I)
    (hI : I.Nonempty) (e : Fin m ↪ Input) (he : ∀ i, e i ∈ I) :
    RestrictedThr e S g o := by
  intro x
  rw [← seed_on]
  change run S g (on (extend e x)) o = _
  have hit {i : Input} (hi : i ∈ on (extend e x)) : ∃ j, e j = i := by
    have hi' := mem_on.mp hi
    by_contra hm
    have hf := extend_off e x (by simpa using hm : ∀ j, e j ≠ i)
    simp [hf] at hi'
  by_cases htwo : two x
  · rw [decide_eq_true htwo]
    obtain ⟨i,j,hij,hi,hj⟩ := htwo
    have hs : ({e i,e j} : Finset Input) ⊆ on (extend e x) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa
      · obtain rfl := Finset.mem_singleton.mp hk
        simpa
    have hv := run_mono hg hs o
    rw [h.2 _ (he i) _ (he j) (fun hh => hij (e.injective hh))] at hv
    exact le_antisymm (Bool.le_true _) hv
  · rw [decide_eq_false htwo]
    by_cases hempty : (on (extend e x)).Nonempty
    · obtain ⟨i,hi⟩ := hempty
      obtain ⟨a,rfl⟩ := hit hi
      have hs : on (extend e x) ⊆ {e a} := by
        intro j hj
        obtain ⟨b,rfl⟩ := hit hj
        have ha : x a = true := by simpa using hi
        have hb : x b = true := by simpa using hj
        have hba : b = a := by
          by_contra hn
          exact htwo ⟨b,a,hn,hb,ha⟩
        simp [hba]
      have hv := run_mono hg hs o
      rw [h.1 _ (he a)] at hv
      exact le_antisymm hv (Bool.false_le _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
      exact solves_empty hg h hI

theorem solves_six_bound {S g o I} (hg : Good 10 S g) (h : solves S g o I) (hc : I.card = 6) :
    13 ≤ S.card := by
  let e := I.orderEmbOfFin hc
  exact thresholdSixRestricted e.toEmbedding hg
    (restricted_of_solves hg h (Finset.card_pos.mp (by omega)) e.toEmbedding
      (I.orderEmbOfFin_mem hc))

theorem solves_of_thr {S g o} (h : Thr S g o 8) : solves S g o Finset.univ := by
  have eval (A : Finset Input) :
      run S g A o = decide (two (fun i => decide (i ∈ A))) := by
    let x : Input → Bool := fun i => decide (i ∈ A)
    have hx : on x = A := by ext i; simp [x]
    simpa only [← seed_on, hx] using h x
  constructor
  · intro i _
    rw [eval]
    apply decide_eq_false
    rintro ⟨a,b,hab,ha,hb⟩
    simp only [Finset.mem_singleton,decide_eq_true_eq] at ha hb
    exact hab (ha.trans hb.symm)
  · intro i _ j _ hij
    rw [eval]
    exact decide_eq_true ⟨i,j,hij,by simp,by simp⟩

theorem from_rep
    (h : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => decide (u ≠ v)) 25) :
    ∃ (S : Finset ℕ) (g : Gates) (o : ℕ), Good 10 S g ∧ S.card ≤ 17 ∧
      solves S g o Finset.univ := by
  obtain ⟨C,hC,hs,hp,hn⟩ := PEqualNP.Outside.L_meta_18830_not.LibraryCrown.crown_to_threshold 8 25 (by decide) h
  obtain ⟨S,g,o,hg,hsize,hev⟩ := fromCircuit (n := 8) hC
  refine ⟨S,g,o,hg,by omega,solves_of_thr (thr_of_tests hg ?_ ?_)⟩
  · intro x hx
    exact (hev x).trans (hp x hx)
  · intro x hx
    exact (hev x).trans (hn x hx)

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown
open PEqualNP.Outside.L_meta_18830_not.Rewrites

def minimal (S : Finset ℕ) : Prop :=
  ∀ T f v, Good 10 T f → solves T f v Finset.univ → S.card ≤ T.card

def noMixed (S : Finset ℕ) (g : Gates) : Prop :=
  ∀ w ∈ S, isAnd g w = false →
    (support S g (left g w) = ∅ ↔ support S g (right g w) = ∅)

noncomputable def lit (S : Finset ℕ) (g : Gates) : Finset ℕ :=
  S.filter (fun w => support S g w ≠ ∅)

theorem absurd_alias {S : Finset ℕ} {g : Gates} {o t b : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S)
    (ht : t ∈ S) (hb : b < t) (heq : ∀ A, run S g A t = run S g A b) : False := by
  have hnew : solves (S.erase t) (rerouteGate g t b) (nrAlias t b o) Finset.univ := by
    constructor
    · intro i hi
      calc
        _ = run S g {i} o := eval_reroute_eq hg hb (heq {i}) o
        _ = false := hs.1 i hi
    · intro i hi j hj hij
      calc
        _ = run S g {i,j} o := eval_reroute_eq hg hb (heq {i,j}) o
        _ = true := hs.2 i hi j hj hij
  have hh := hm _ _ _ (reroute_good hg hb) hnew
  exact (Nat.not_lt_of_ge hh) (Finset.card_erase_lt_of_mem ht)

theorem absurd_compatible {S : Finset ℕ} {g : Gates} {o t b : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S)
    (ht : t ∈ S) (hb : b < t)
    (heq : ∀ i : Input, run S g {i} t = run S g {i} b)
    (hup : ∀ A, run S g A t ≤ run S g A b) : False := by
  have hnew : solves (S.erase t) (rerouteGate g t b) (nrAlias t b o) Finset.univ := by
    constructor
    · intro i hi
      calc
        _ = run S g {i} o := eval_reroute_eq hg hb (heq i) o
        _ = false := hs.1 i hi
    · intro i hi j hj hij
      have h := eval_reroute_le (x := seed {i,j}) hg hb (hup {i,j}) o
      change run S g {i,j} o ≤ _ at h
      rw [hs.2 i hi j hj hij] at h
      exact Bool.le_antisymm (by simp) h
  have hh := hm _ _ _ (reroute_good hg hb) hnew
  exact (Nat.not_lt_of_ge hh) (Finset.card_erase_lt_of_mem ht)

theorem operands_distinct {S : Finset ℕ} {g : Gates} {o w : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S) (hw : w ∈ S) :
    left g w ≠ right g w := by
  intro e
  apply absurd_alias hg hs hm hw (hg w hw).2.1
  intro A
  rw [run_gate hg hw A, ← e]
  cases isAnd g w <;> simp [bin]

theorem operand_nofixed {S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S) :
    ∀ w ∈ S, ∀ r, reads g w r → r ∈ S ∨ ∃ i : Input, raw i = r := by
  intro w hw r hr
  by_cases hg' : r ∈ S
  · exact Or.inl hg'
  by_cases hi : ∃ i : Input, raw i = r
  · exact Or.inr hi
  have hfixed : fixedValue S r := ⟨hg', hi⟩
  obtain ⟨t, htw, harg, _⟩ := bin_for_read hg hw hr ∅
  have hev (A : Finset Input) : run S g A w = bin (isAnd g w) (run S g A r) (run S g A t) := by
    rcases harg with ⟨a,b⟩ | ⟨a,b⟩
    · rw [run_gate hg hw A, a, b]
    · rw [run_gate hg hw A, a, b]
      cases isAnd g w <;> simp [bin, Bool.and_comm, Bool.or_comm]
  have hc : ∀ A, run S g A r = decide (r = 0) := fun A => run_fixed A hfixed
  have hwpos : 10 ≤ w := (hg w hw).1
  exfalso
  cases hop : isAnd g w <;> by_cases hz : r = 0
  · apply absurd_alias hg hs hm hw (b := 0) (by omega)
    intro A
    simp [hev A, hop, hz, bin, run_zero hg]
  · apply absurd_alias hg hs hm hw htw
    intro A
    simp [hev A, hop, hc A, hz, bin]
  · apply absurd_alias hg hs hm hw htw
    intro A
    simp [hev A, hop, hz, bin, run_zero hg]
  · apply absurd_alias hg hs hm hw (b := 1) (by omega)
    intro A
    simp [hev A, hop, hc A, hz, bin, run_one hg]

theorem forbids_dead_gate {S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S) :
    ∀ w ∈ S, w ≠ o → ∃ v ∈ S, reads g v w := by
  intro w hw hwo
  by_contra! ha
  have outside (k : ℕ) : k ≠ w → ¬ Depends S g w k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkw hd
      cases hd with
      | self => exact hkw rfl
      | left hk hanc =>
        by_cases he : left g k = w
        · exact ha k hk (Or.inl he)
        · exact ih _ (hg k hk).2.1 he hanc
      | right hk hanc =>
        by_cases he : right g k = w
        · exact ha k hk (Or.inr he)
        · exact ih _ (hg k hk).2.2 he hanc
  have hdep : ¬ Depends S g w o := outside o hwo.symm
  have hb : 1 < w := by have := (hg w hw).1; omega
  have horiz (A : Finset Input) : run (S.erase w) (rerouteGate g w 1) A o = run S g A o :=
    eval_reroute_outside hg hb o hdep
  have hnew : solves (S.erase w) (rerouteGate g w 1) o Finset.univ := by
    constructor
    · intro i hi
      rw [horiz, hs.1 i hi]
    · intro i hi j hj hij
      rw [horiz, hs.2 i hi j hj hij]
  exact (Nat.not_lt_of_ge (hm _ _ _ (reroute_good hg hb) hnew)) (Finset.card_erase_lt_of_mem hw)

theorem and_incomparable {S : Finset ℕ} {g : Gates} {o w : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S) (hw : w ∈ S)
    (ha : isAnd g w = true) :
    ¬ (support S g (left g w) ⊆ support S g (right g w)) ∧
    ¬ (support S g (right g w) ⊆ support S g (left g w)) := by
  constructor
  · intro he
    apply absurd_compatible hg hs hm hw (hg w hw).2.1
    · intro i
      rw [run_gate hg hw, ha]
      have hh : run S g {i} (left g w) = true → run S g {i} (right g w) = true := by
        simpa using fun h : i ∈ support S g (left g w) => he h
      cases hl : run S g {i} (left g w) <;> simp [bin, hl, hh]
    · intro A
      rw [run_gate hg hw, ha]
      cases run S g A (left g w) <;> simp [bin]
  · intro he
    apply absurd_compatible hg hs hm hw (hg w hw).2.2
    · intro i
      rw [run_gate hg hw, ha]
      have hh : run S g {i} (right g w) = true → run S g {i} (left g w) = true := by
        simpa using fun h : i ∈ support S g (right g w) => he h
      cases hr : run S g {i} (right g w) <;> simp [bin, hr, hh]
    · intro A
      rw [run_gate hg hw, ha]
      cases run S g A (right g w) <;> simp [bin]

theorem output_gate {S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) : o ∈ S := by
  by_contra ho
  by_cases hraw : ∃ i : Input, raw i = o
  · obtain ⟨i, rfl⟩ := hraw
    have h := hs.1 i (Finset.mem_univ _)
    simp [run_raw hg] at h
  · have hconst : fixedValue S o := ⟨ho, hraw⟩
    have h0 := hs.1 0 (Finset.mem_univ _)
    have h1 := hs.2 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
    rw [run_fixed _ hconst] at h0 h1
    have hf := h0.symm.trans h1
    contradiction

theorem and_operands_lit {S : Finset ℕ} {g : Gates} {o w : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S)
    (hw : w ∈ S) (ho : isAnd g w = true) :
    support S g (left g w) ≠ ∅ ∧ support S g (right g w) ≠ ∅ := by
  obtain ⟨hl, hr⟩ := and_incomparable hg hs hm hw ho
  constructor
  · intro h; exact hl (by rw [h]; exact Finset.empty_subset _)
  · intro h; exact hr (by rw [h]; exact Finset.empty_subset _)

theorem no_duplicate_gate {S : Finset ℕ} {g : Gates} {o u v : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S)
    (hu : u ∈ S) (hv : v ∈ S) (hop : isAnd g u = isAnd g v)
    (hpair : ({left g u, right g u} : Finset ℕ) = {left g v, right g v}) : u = v := by
  have hadist := operands_distinct hg hs hm hu
  have hbdist := operands_distinct hg hs hm hv
  have hl : left g u ∈ ({left g v, right g v} : Finset ℕ) := by rw [← hpair]; simp
  have hr : right g u ∈ ({left g v, right g v} : Finset ℕ) := by rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
  have heq (A : Finset Input) : run S g A u = run S g A v := by
    rw [run_gate hg hu, run_gate hg hv, hop]
    rcases hl with hl | hl <;> rcases hr with hr | hr
    · exact (hadist (hl.trans hr.symm)).elim
    · rw [hl, hr]
    · rw [hl, hr]
      cases isAnd g v <;> simp [bin, Bool.and_comm, Bool.or_comm]
    · exact (hadist (hl.trans hr.symm)).elim
  rcases lt_trichotomy u v with h | h | h
  · exact (absurd_alias hg hs hm hv h (fun A => (heq A).symm)).elim
  · exact h
  · exact (absurd_alias hg hs hm hu h heq).elim

theorem no_or_absorption {S : Finset ℕ} {g : Gates} {o q t r : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hm : minimal S)
    (hq : q ∈ S) (ht : t ∈ S) (hqo : isAnd g q = false) (hto : isAnd g t = false)
    (hqr : reads g q r) (htq : reads g t q) (htr : reads g t r) : False := by
  have hrq : r < q := by
    rcases hqr with h | h
    · rw [← h]; exact (hg q hq).2.1
    · rw [← h]; exact (hg q hq).2.2
  obtain ⟨r', hlt, hu, _⟩ := bin_for_read hg hq hqr ∅
  have hdom (A : Finset Input) : run S g A r ≤ run S g A q := by
    rw [run_gate hg hq, hqo]
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    all_goals cases run S g A r <;> cases run S g A r' <;> decide
  have hqt : q < t := by
    rcases htq with h | h
    · rw [← h]; exact (hg t ht).2.1
    · rw [← h]; exact (hg t ht).2.2
  have absorb (a b : Bool) (h : a ≤ b) : (a || b) = b := by
    cases a <;> cases b <;> try rfl
    have hn : ¬ ((true : Bool) ≤ false) := by decide +kernel
    exact (hn h).elim
  apply absurd_alias hg hs hm ht hqt
  intro A
  rw [run_gate hg ht, hto]
  have hk := hdom A
  rcases htq with hq' | hq' <;> rcases htr with hr' | hr'
  · exact (hrq.ne (hr'.symm.trans hq')).elim
  · rw [hq', hr']
    simpa only [bin, Bool.false_eq_true, ite_false, Bool.or_comm] using absorb _ _ hk
  · rw [hq', hr']
    simpa only [bin, Bool.false_eq_true, ite_false] using absorb _ _ hk
  · exact (hrq.ne (hr'.symm.trans hq')).elim

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

private theorem mixed_run_alias {S : Finset ℕ} {g : Gates} {t : ℕ}
    (hg : Good 10 S g) (ht : t ∈ S) (hOr : isAnd g t = false)
    (hMixed : ¬(support S g (left g t) = ∅ ↔ support S g (right g t) = ∅)) :
    ∃ d b : ℕ, d < t ∧ b < t ∧ support S g d = ∅ ∧ support S g b ≠ ∅ ∧
      ∀ x, val S g x t = (val S g x d || val S g x b) := by
  change (g t).1 = false at hOr
  by_cases hL : support S g (left g t) = ∅
  · have hR : support S g (right g t) ≠ ∅ := fun h => hMixed ⟨fun _ => h, fun _ => hL⟩
    refine ⟨left g t, right g t, (hg t ht).2.1, (hg t ht).2.2, hL, hR, ?_⟩
    intro x
    rw [vin hg ht, hOr]
    rfl
  · have hR : support S g (right g t) = ∅ := by
      by_contra h
      exact hMixed ⟨fun hL' => (hL hL').elim, fun hR' => (h hR').elim⟩
    refine ⟨right g t, left g t, (hg t ht).2.2, (hg t ht).2.1, hR, hL, ?_⟩
    intro x
    rw [vin hg ht, hOr]
    exact Bool.or_comm _ _

theorem hoist_mixed_step {S : Finset ℕ} {g : Gates} {o t : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (ht : t ∈ S) (hOr : isAnd g t = false)
    (hMixed : ¬(support S g (left g t) = ∅ ↔ support S g (right g t) = ∅)) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ f : ℕ,
      Good 10 T h ∧ solves T h f Finset.univ ∧ T.card ≤ S.card ∧
        (T.filter (fun w => support T h w ≠ ∅)).card <
          (S.filter (fun w => support S g w ≠ ∅)).card := by
  obtain ⟨d, b, hdt, hbt, hd, hb, hv⟩ := mixed_run_alias hg ht hOr hMixed
  let f := S.sup id + o + 11
  have hf (w : ℕ) (hw : w ∈ S) : w < f := by
    have h := Finset.le_sup (f := id) hw
    change w ≤ S.sup id at h
    dsimp [f]
    omega
  have hof : o < f := by dsimp [f]; omega
  have hHf : 10 ≤ f := by dsimp [f]; omega
  have hdf : d < f := hdt.trans (hf t ht)
  let T := nrSet S t f
  let h := nrGate g t b d o f
  have hT : Good 10 T h := by
    intro w hw
    change w ∈ insert f (S.erase t) at hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa [h, nrGate] using And.intro hHf (And.intro hdf ((nrAliasLe hbt o).trans_lt hof))
    · have hws := (Finset.mem_erase.mp hw).2
      obtain ⟨hH, h₁, h₂⟩ := hg w hws
      simpa [h, nrGate, (hf w hws).ne] using
        And.intro hH (And.intro ((nrAliasLe hbt _).trans_lt h₁) ((nrAliasLe hbt _).trans_lt h₂))
  have heq (A : Finset Input) (w : ℕ) (hwf : w < f) (hx : w < t ∨ run S g A d = false) :
      run T h A (nrAlias t b w) = run S g A w :=
    nrEval hg hT hbt hv (seed A) w hwf hx
  have hdeq (A : Finset Input) : run T h A d = run S g A d := by
    simpa only [nrAlias, ite_eq_right hdt.ne] using heq A d hdf (Or.inl hdt)
  have hfT : f ∈ T := Finset.mem_insert_self _ _
  have hfeq (A : Finset Input) : run T h A f = (run S g A d || run T h A (nrAlias t b o)) := by
    change val T h (seed A) f = _
    rw [vin hT hfT]
    simp only [h, nrGate, bin]
    exact congrArg (fun v => v || run T h A (nrAlias t b o)) (hdeq A)
  have hdark (i : Input) : run S g {i} d = false := by
    apply support_iff_false.mp
    simp [hd]
  have hsol : solves T h f Finset.univ := by
    constructor
    · intro i hi
      rw [hfeq, hdark i, Bool.false_or, heq _ o hof (Or.inr (hdark i))]
      exact hs.1 i hi
    · intro i hi j hj hij
      rw [hfeq]
      cases hdx : run S g {i,j} d with
      | false =>
        rw [Bool.false_or, heq _ o hof (Or.inr hdx)]
        exact hs.2 i hi j hj hij
      | true => rfl
  have hfDark : support T h f = ∅ := solves_dark hsol
  have hsub : T.filter (fun w => support T h w ≠ ∅) ⊆
      (S.filter (fun w => support S g w ≠ ∅)).erase t := by
    intro w hw
    obtain ⟨hwT, hnw⟩ := Finset.mem_filter.mp hw
    rcases Finset.mem_insert.mp hwT with rfl | he
    · exact (hnw hfDark).elim
    · obtain ⟨hwt, hws⟩ := Finset.mem_erase.mp he
      refine Finset.mem_erase.mpr ⟨hwt, Finset.mem_filter.mpr ⟨hws, ?_⟩⟩
      intro hEmpty
      apply hnw
      ext i
      have hi : run S g {i} w = false := support_iff_false.mp (by simp [hEmpty])
      have hval := heq {i} w (hf w hws) (Or.inr (hdark i))
      rw [nrAlias, ite_eq_right hwt] at hval
      simp [hval, hi]
  have hcs : T.card ≤ S.card :=
    (Finset.card_insert_le f (S.erase t)).trans (Finset.card_erase_add_one ht).le
  have htLit : t ∈ S.filter (fun w => support S g w ≠ ∅) := by
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    have hsupp : support S g t = support S g b := by
      ext i
      rw [mem_support, mem_support]
      change val S g (seed {i}) t = true ↔ _
      rw [hv]
      change (run S g {i} d || run S g {i} b) = true ↔ _
      rw [hdark i, Bool.false_or]
    rw [hsupp]
    exact hb
  exact ⟨T, h, f, hT, hsol, hcs, (Finset.card_le_card hsub).trans_lt
    (Finset.card_erase_lt_of_mem htLit)⟩

theorem hoist_mixed {S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ f : ℕ,
      Good 10 T h ∧ solves T h f Finset.univ ∧ T.card ≤ S.card ∧
        ∀ w ∈ T, isAnd h w = false →
          (support T h (left h w) = ∅ ↔ support T h (right h w) = ∅) := by
  generalize hn : (S.filter (fun w => support S g w ≠ ∅)).card = n
  induction n using Nat.strong_induction_on generalizing S g o with
  | ind n ih =>
    by_cases hnorm : ∀ w ∈ S, isAnd g w = false →
        (support S g (left g w) = ∅ ↔ support S g (right g w) = ∅)
    · exact ⟨S, g, o, hg, hs, le_rfl, hnorm⟩
    push Not at hnorm
    obtain ⟨t, ht, hOr, hMixed⟩ := hnorm
    have hnMixed : ¬(support S g (left g t) = ∅ ↔ support S g (right g t) = ∅) := by
      intro e
      rcases hMixed with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · exact hR.ne_empty (e.mp hL)
      · exact hL.ne_empty (e.mpr hR)
    obtain ⟨T, h, f, hT, hsol, hCard, hLt⟩ := hoist_mixed_step hg hs ht hOr hnMixed
    obtain ⟨U, k, p, hU, hSol, hCard', hNorm⟩ := ih _ (hLt.trans_le hn.le) hT hsol rfl
    exact ⟨U, k, p, hU, hSol, hCard'.trans hCard, hNorm⟩

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown
open PEqualNP.Outside.L_meta_18830_not.Rewrites

def readerAlias (g : Gates) (w r : ℕ) : ℕ :=
  if isAnd g w then 1 else if left g w = r then right g w else left g w

theorem readerAlias_lt {S g w r} (hg : Good 10 S g) (hw : w ∈ S) :
    readerAlias g w r < w := by
  unfold readerAlias
  split
  · have := (hg w hw).1
    omega
  · split
    · exact (hg w hw).2.2
    · exact (hg w hw).2.1

theorem readerAlias_eq {S g w r A} (hg : Good 10 S g) (hw : w ∈ S)
    (hr : reads g w r) (hz : run S g A r = false) :
    run S g A w = run S g A (readerAlias g w r) := by
  unfold run at hz ⊢
  rw [vin hg hw]
  by_cases hl : left g w = r
  · rw [show (g w).2.1 = r from hl, hz]
    cases ha : isAnd g w <;> simp [readerAlias, ha, hl, bin, run_one hg]
  · have he := hr.resolve_left hl
    rw [show (g w).2.2 = r from he, hz]
    cases ha : isAnd g w <;> simp [readerAlias, ha, hl, bin, run_one hg]

theorem solves_chase {S g o I D r} (hg : Good 10 S g) (hs : solves S g o I)
    (hr : ∀ d ∈ D, r d < d)
    (ha : ∀ A ⊆ I, ∀ d ∈ D, run S g A d = run S g A (r d)) :
    solves (S \ D) (substGate D (chase D r hr) g) (chase D r hr o) I := by
  constructor
  · intro i hi
    exact (eval_chase_eq hg hr (ha {i} (by simpa)) o).trans (hs.1 i hi)
  · intro i hi j hj hij
    have hpair : {i,j} ⊆ I := by
      intro a ha
      simp at ha
      rcases ha with rfl | rfl
      · exact hi
      · exact hj
    exact (eval_chase_eq hg hr (ha {i,j} hpair) o).trans (hs.2 i hi j hj hij)

def readerBound (I : Finset Input) (k : ℕ) : Prop :=
  ∀ (T : Finset ℕ) (f : Gates) (v : ℕ), Good 10 T f → solves T f v I → k ≤ T.card

theorem card_delete_le {S g o I D k} {r : ℕ → ℕ} (hg : Good 10 S g) (hs : solves S g o I)
    (hD : D ⊆ S) (hr : ∀ d ∈ D, r d < d)
    (ha : ∀ A ⊆ I, ∀ d ∈ D, run S g A d = run S g A (r d))
    (hk : readerBound I k) :
    D.card + k ≤ S.card := by
  have h := hk _ _ _ (chase_good hg hr) (solves_chase hg hs hr ha)
  rw [card_subst hD] at h
  have := Finset.card_le_card hD
  omega

theorem solves_subset {S g o I J} (hs : solves S g o I) (h : J ⊆ I) :
    solves S g o J :=
  ⟨fun i hi => hs.1 i (h hi), fun i hi j hj => hs.2 i (h hi) j (h hj)⟩

theorem solves_output_mem {S g o I} (hg : Good 10 S g) (hs : solves S g o I)
    (hI : 2 ≤ I.card) : o ∈ S := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hI
  by_contra ho
  by_cases hor : ∃ k : Input, raw k = o
  · obtain ⟨k, rfl⟩ := hor
    have hp := hs.2 i hi j hj hij
    rw [run_raw hg] at hp
    have hk : k ∈ I := Finset.mem_insert.mp (of_decide_eq_true hp) |>.elim
      (fun h => h.symm ▸ hi) (fun h => (Finset.mem_singleton.mp h).symm ▸ hj)
    simpa [run_raw hg] using hs.1 k hk
  · have hfix : fixedValue S o := ⟨ho, hor⟩
    exact Bool.noConfusion ((hs.1 i hi).symm.trans
      ((run_fixed {i} hfix).trans ((run_fixed {i,j} hfix).symm.trans (hs.2 i hi j hj hij))))

theorem gate_readers_nonempty {S g o I w} (hg : Good 10 S g)
    (hs : solves S g o I) (hmin : readerBound I S.card)
    (hw : w ∈ S) (hwo : w ≠ o) : (readers S g w).Nonempty := by
  classical
  by_contra h
  have hnone : ∀ v ∈ S, ¬reads g v w := fun v hv hr => h ⟨v, mem_readers.mpr ⟨hv,hr⟩⟩
  have hout : ¬Depends S g w o := by
    clear hs
    intro hdep
    induction hdep with
    | self => exact hwo rfl
    | left hv hp ih =>
      apply ih
      intro e
      exact hnone _ hv (.inl e.symm)
    | right hv hp ih =>
      apply ih
      intro e
      exact hnone _ hv (.inr e.symm)
  have hlt : 1 < w := by have := (hg w hw).1; omega
  have he (A : Finset Input) := eval_reroute_outside (x := seed A) hg hlt o hout
  have hss : solves (S.erase w) (rerouteGate g w 1) o I :=
    ⟨fun i hi => (he {i}).trans (hs.1 i hi),
      fun i hi j hj hij => (he {i,j}).trans (hs.2 i hi j hj hij)⟩
  have hc := hmin _ _ _ (reroute_good hg hlt) hss
  have hltcard := Finset.card_erase_lt_of_mem hw
  omega

theorem raw_readers_card {S g o I i k} (hg : Good 10 S g) (hs : solves S g o I)
    (hk : readerBound (I.erase i) k) :
    (readers S g (raw i)).card + k ≤ S.card := by
  apply card_delete_le hg (solves_subset hs (Finset.erase_subset i I))
    (D := readers S g (raw i)) (r := fun w => readerAlias g w (raw i)) _ _ _ hk
  · exact fun _ hw => (mem_readers.mp hw).1
  · exact fun _ hw => readerAlias_lt hg (mem_readers.mp hw).1
  · intro A hA w hw
    obtain ⟨hw, hr⟩ := mem_readers.mp hw
    apply readerAlias_eq hg hw hr
    simp [run_raw hg, show i ∉ A from fun h => (Finset.notMem_erase i I) (hA h)]

theorem raw_and_readers_card {S g o I i k w} (hg : Good 10 S g) (hs : solves S g o I)
    (hw : w ∈ readers S g (raw i)) (ha : isAnd g w = true)
    (hk : readerBound (I.erase i) k) :
    (readers S g (raw i) ∪ readers S g w).card + k ≤ S.card := by
  classical
  let a := raw i
  let r (v : ℕ) := if reads g v a then readerAlias g v a else readerAlias g v w
  apply card_delete_le hg (solves_subset hs (Finset.erase_subset i I))
    (D := readers S g a ∪ readers S g w) (r := r) _ _ _ hk
  · intro v hv
    exact (Finset.mem_union.mp hv).elim (fun h => (mem_readers.mp h).1)
      (fun h => (mem_readers.mp h).1)
  · intro v hv
    have hvS := (Finset.mem_union.mp hv).elim (fun h => (mem_readers.mp h).1)
      (fun h => (mem_readers.mp h).1)
    unfold r
    split <;> exact readerAlias_lt hg hvS
  · intro A hA v hv
    have hz : run S g A a = false := by
      simp [a, run_raw hg, show i ∉ A from fun h => (Finset.notMem_erase i I) (hA h)]
    have hwz := readerAlias_eq hg (mem_readers.mp hw).1 (mem_readers.mp hw).2 hz
    simp [readerAlias, ha, run_one hg] at hwz
    by_cases hr : reads g v a
    · have hvS := (Finset.mem_union.mp hv).elim (fun h => (mem_readers.mp h).1)
        (fun h => (mem_readers.mp h).1)
      simpa [r, hr] using readerAlias_eq hg hvS hr hz
    · have hvw := (Finset.mem_union.mp hv).resolve_left (fun h => hr (mem_readers.mp h).2)
      simpa [r, hr] using readerAlias_eq hg (mem_readers.mp hvw).1 (mem_readers.mp hvw).2 hwz

theorem reads2_eval {S g w a b} (hg : Good 10 S g) (hw : w ∈ S)
    (ha : reads g w a) (hb : reads g w b) (hne : a ≠ b) (A : Finset Input) :
    run S g A w = bin (isAnd g w) (run S g A a) (run S g A b) := by
  obtain ⟨t, _, he, hv⟩ := bin_for_read hg hw ha A
  have ht : t = b := by
    rcases he with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rcases hb with h | h
      · exact (hne (hl.symm.trans h)).elim
      · exact hr.symm.trans h
    · rcases hb with h | h
      · exact hl.symm.trans h
      · exact (hne (hr.symm.trans h)).elim
  simpa [ht] using hv

theorem no_dominated_reader {S g o I w a b} (hg : Good 10 S g) (hs : solves S g o I)
    (hmin : readerBound I S.card) (hw : w ∈ S)
    (ha : reads g w a) (hb : reads g w b) (hne : a ≠ b)
    (hle : ∀ A ⊆ I, run S g A a ≤ run S g A b) : False := by
  let r (_ : ℕ) := if isAnd g w then a else b
  have read_lt {v : ℕ} (h : reads g w v) : v < w :=
    h.elim (fun e => e ▸ (hg w hw).2.1) (fun e => e ▸ (hg w hw).2.2)
  have hcard := card_delete_le hg hs (D := {w}) (r := r) (by simpa)
    (by
      intro d hd
      have he := Finset.mem_singleton.mp hd
      subst d
      unfold r
      split
      · exact read_lt ha
      · exact read_lt hb)
    (by
      intro A hA d hd
      have he := Finset.mem_singleton.mp hd
      subst d
      have hv := reads2_eval hg hw ha hb hne A
      have h := hle A hA
      rw [hv]
      cases hop : isAnd g w <;> cases hval : run S g A a <;> cases hval' : run S g A b <;>
        simp [bin, r, hop, hval, hval'] at h ⊢ <;> exact (by decide : ¬((true : Bool) ≤ false)) h) hmin
  simp at hcard

theorem raw_and_at_most_one {S g o I i k w} (hg : Good 10 S g) (hs : solves S g o I)
    (hmin : readerBound I S.card) (hI : 3 ≤ I.card)
    (hw : w ∈ readers S g (raw i)) (ha : isAnd g w = true)
    (hk : readerBound (I.erase i) k) (hbudget : S.card ≤ k + 2) :
    (readers S g (raw i)).card ≤ 1 := by
  classical
  have hicard : 1 < (I.erase i).card := by
    by_cases hi : i ∈ I
    · rw [Finset.card_erase_of_mem hi]
      omega
    · rw [Finset.erase_eq_of_notMem hi]
      omega
  obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.mp hicard
  obtain ⟨t, _, _, hv⟩ := bin_for_read hg (mem_readers.mp hw).1 (mem_readers.mp hw).2 {j,l}
  have hwout : w ≠ o := by
    intro e
    have hp := hs.2 j (Finset.mem_of_mem_erase hj) l (Finset.mem_of_mem_erase hl) hjl
    rw [← e, hv] at hp
    simp [ha, bin, run_raw hg, Ne.symm (Finset.ne_of_mem_erase hj),
      Ne.symm (Finset.ne_of_mem_erase hl)] at hp
  obtain ⟨v, hv⟩ := gate_readers_nonempty hg hs hmin (mem_readers.mp hw).1 hwout
  have hva : v ∉ readers S g (raw i) := by
    intro h
    apply no_dominated_reader hg hs hmin (mem_readers.mp hv).1 (mem_readers.mp hv).2
      (mem_readers.mp h).2
    · intro e
      have := (hg w (mem_readers.mp hw).1).1
      have := i.isLt
      dsimp [raw] at e
      omega
    · intro A _
      obtain ⟨p, _, _, hp⟩ := bin_for_read hg (mem_readers.mp hw).1 (mem_readers.mp hw).2 A
      rw [hp]
      cases hraw : run S g A (raw i) <;> simp [bin, ha]
  have hcard := raw_and_readers_card hg hs hw ha hk
  have hle : insert v (readers S g (raw i)) ⊆ readers S g (raw i) ∪ readers S g w := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact Finset.mem_union_right _ hv
    · exact Finset.mem_union_left _ h
  have hle' := Finset.card_le_card hle
  rw [Finset.card_insert_of_notMem hva] at hle'
  omega

theorem seed_insert_agrees {i : Input} {A : Finset Input} {v : ℕ} (hv : v ≠ raw i) :
    seed (insert i A) v = seed A v := by
  unfold seed
  rw [decide_eq_decide]
  constructor
  · rintro (h | ⟨j, hj, e⟩)
    · exact Or.inl h
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hv e.symm).elim
      · exact Or.inr ⟨j, hj, e⟩
  · exact fun h => h.imp_right (fun ⟨j, hj, e⟩ => ⟨j, Finset.mem_insert_of_mem hj, e⟩)

theorem raw_reader_detects {S g o I i j w} (hg : Good 10 S g) (hs : solves S g o I)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (honly : readers S g (raw i) = {w}) :
    run S g {j} w = false ∧ run S g {i,j} w = true := by
  have hout := solves_output_mem hg hs (Finset.one_lt_card.mpr ⟨i,hi,j,hj,hne⟩)
  have hraw : o ≠ raw i := by
    intro e
    have := (hg _ hout).1
    have := i.isLt
    dsimp [raw] at e
    omega
  have he : run S g {i,j} w ≠ run S g {j} w := by
    intro hw
    have h := eval_congr_unique_reader (x := seed {i,j}) (y := seed {j}) hg
      (fun _ _ h => seed_insert_agrees h)
      (fun t ht hr => Finset.mem_singleton.mp (honly ▸ (mem_readers.mpr ⟨ht, hr⟩ :
         t ∈ readers S g (raw i)))) hw o hraw
    exact Bool.noConfusion ((hs.2 i hi j hj hne).symm.trans (h.trans (hs.1 j hj)))
  have hm := run_mono hg (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self j {i}) :
    ({j} : Finset Input) ⊆ {j,i}) w
  rw [Finset.pair_comm] at hm
  cases h1 : run S g {j} w <;> cases h2 : run S g {i,j} w <;>
    simp [h1, h2] at he hm ⊢
  exact (by decide : ¬((true : Bool) ≤ false)) hm

theorem run_agrees_below_reader {S g i w p} (hg : Good 10 S g)
    (honly : readers S g (raw i) = {w}) (hwp : p < w)
    (hp : p ≠ raw i) (A : Finset Input) :
    run S g (insert i A) p = run S g A p := by
  apply eval_congr_ancestors hg
  intro a _ h
  apply seed_insert_agrees
  intro e
  subst a
  have hreach {v} (hd : Depends S g (raw i) v) : v = raw i ∨ w ≤ v := by
    induction hd with
    | self => exact Or.inl rfl
    | @left v hv _ ih =>
      exact Or.inr (ih.elim
        (fun e => (Finset.mem_singleton.mp (honly ▸ (mem_readers.mpr ⟨hv, .inl e⟩ :
          v ∈ readers S g (raw i)))).symm.le)
        (fun hh => hh.trans (hg _ hv).2.1.le))
    | @right v hv _ ih =>
      exact Or.inr (ih.elim
        (fun e => (Finset.mem_singleton.mp (honly ▸ (mem_readers.mpr ⟨hv, .inr e⟩ :
          v ∈ readers S g (raw i)))).symm.le)
        (fun hh => hh.trans (hg _ hv).2.2.le))
  exact (hreach h).elim hp (fun h => (not_le_of_gt hwp) h)

theorem run_empty_false_of_no_fixed {S g} (hg : Good 10 S g)
    (hf : ∀ v ∈ S, ∀ r, reads g v r → r ∈ S ∨ ∃ i : Input, raw i = r)
    {v} (hv : v ∈ S ∨ ∃ i : Input, raw i = v) : run S g ∅ v = false := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rcases hv with hv | ⟨i, rfl⟩
    · have ha := ih _ (hg _ hv).2.1 (hf v hv _ (.inl rfl))
      have hb := ih _ (hg _ hv).2.2 (hf v hv _ (.inr rfl))
      change val S g (seed ∅) v = false
      rw [vin hg hv]
      change bin (isAnd g v) (run S g ∅ (left g v)) (run S g ∅ (right g v)) = false
      rw [ha, hb]
      cases isAnd g v <;> rfl
    · simp [run_raw hg]

theorem no_duplicate_operands {S g o I w} (hg : Good 10 S g) (hs : solves S g o I)
    (hmin : readerBound I S.card) (hw : w ∈ S) (he : left g w = right g w) : False := by
  have h := card_delete_le hg hs (D := {w}) (r := fun _ => left g w) (by simpa)
    (by intro d hd; have := Finset.mem_singleton.mp hd; subst d; exact (hg w hw).2.1)
    (by
      intro A _ d hd
      have := Finset.mem_singleton.mp hd
      subst d
      change val S g (seed A) w = _
      rw [vin hg hw]
      change bin (isAnd g w) (run S g A (left g w)) (run S g A (right g w)) = _
      rw [← he]
      cases isAnd g w <;> simp [bin]) hmin
  simp at h

theorem raw_reader_nonempty {S g o I i} (hg : Good 10 S g) (hs : solves S g o I)
    (hi : i ∈ I) (hI : 2 ≤ I.card) : (readers S g (raw i)).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hI
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ I, j ≠ i := by
    by_cases e : a = i
    · exact ⟨b, hb, fun h => hab (e.trans h.symm)⟩
    · exact ⟨a, ha, e⟩
  have hout := solves_output_mem hg hs hI
  have hraw : o ∉ ({raw i} : Finset ℕ) := by
    intro ho
    have e := Finset.mem_singleton.mp ho
    have := (hg _ hout).1
    have := i.isLt
    dsimp [raw] at e
    omega
  by_contra h
  have he := eval_congr_readers (I := {raw i}) (T := ∅) (x := seed {i,j}) (y := seed {j}) hg
      (fun _ _ h => seed_insert_agrees (by simpa using h))
      (by
        intro t ht hr
        exact (h ⟨t, mem_readers.mpr ⟨ht, by simpa [reads] using hr⟩⟩).elim)
      (by simp) o hraw
  exact Bool.noConfusion ((hs.2 i hi j hj hij.symm).symm.trans (he.trans (hs.1 j hj)))

theorem raw_reader_or_not_unique {S g o i w}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hmin : readerBound Finset.univ S.card)
    (hf : ∀ v ∈ S, ∀ r, reads g v r → r ∈ S ∨ ∃ i : Input, raw i = r)
    (hm : ∀ v ∈ S, isAnd g v = false →
      (support S g (left g v) = ∅ ↔ support S g (right g v) = ∅))
    (honly : readers S g (raw i) = {w}) (ha : isAnd g w = false) : False := by
  have hw := mem_readers.mp (honly.symm ▸ Finset.mem_singleton_self w)
  obtain ⟨p, hp, hor, _⟩ := bin_for_read hg hw.1 hw.2 ({i} : Finset Input)
  have hne : p ≠ raw i := by
    intro e
    subst p
    apply no_duplicate_operands hg hs hmin hw.1
    rcases hor with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> exact h₁.trans h₂.symm
  have hpos (j : Input) (hij : i ≠ j) : run S g {j} p = false := by
    have hwj := (raw_reader_detects hg hs (Finset.mem_univ i) (Finset.mem_univ j) hij honly).1
    have h := reads2_eval hg hw.1 hw.2
      (show reads g w p from hor.elim (fun h => .inr h.2) (fun h => .inl h.1)) hne.symm {j}
    rw [hwj] at h
    simpa [ha, bin, run_raw hg, hij] using h.symm
  have hi0 := run_agrees_below_reader hg honly hp hne ∅
  have hfree : p ∈ S ∨ ∃ k : Input, raw k = p :=
    hf w hw.1 p (hor.elim (fun h => .inr h.2) (fun h => .inl h.1))
  have hsupp : support S g p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j
    apply support_iff_false.mpr
    by_cases e : i = j
    · subst j
      exact hi0.trans (run_empty_false_of_no_fixed hg hf hfree)
    · exact hpos j e
  have hraw : support S g (raw i) ≠ ∅ := by simp [support_raw hg]
  rcases hor with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact hraw ((hm w hw.1 ha).mpr (h₂ ▸ hsupp) |> fun h => h₁ ▸ h)
  · exact hraw ((hm w hw.1 ha).mp (h₁ ▸ hsupp) |> fun h => h₂ ▸ h)

private theorem chase_ne_of_aliases_ne {D r} (hr : ∀ d ∈ D, r d < d) {p x}
    (hne : ∀ d ∈ D, r d ≠ p) (hx : x ≠ p) : chase D r hr x ≠ p := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [chase]
    split
    · rename_i h
      exact ih _ (hr _ h) (hne _ h)
    · exact hx

theorem raw_reader_and_not_unique {S g o i w k}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hmin : readerBound Finset.univ S.card)
    (hf : ∀ v ∈ S, ∀ r, reads g v r → r ∈ S ∨ ∃ i : Input, raw i = r)
    (honly : readers S g (raw i) = {w}) (ha : isAnd g w = true)
    (hk : readerBound (Finset.univ.erase i) k) (hbudget : S.card ≤ k + 2) : False := by
  classical
  let J : Finset Input := Finset.univ.erase i
  have hJ : J.card = 7 := by simp [J]
  have hss := solves_subset hs (Finset.erase_subset i Finset.univ)
  have hw := mem_readers.mp (honly.symm ▸ Finset.mem_singleton_self w)
  obtain ⟨p, hp, hor, _⟩ := bin_for_read hg hw.1 hw.2 ({i} : Finset Input)
  have hreadp : reads g w p := hor.elim (fun h => .inr h.2) (fun h => .inl h.1)
  have hpne : p ≠ raw i := by
    intro e
    subst p
    apply no_duplicate_operands hg hs hmin hw.1
    rcases hor with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> exact h₁.trans h₂.symm
  have hAnd (A : Finset Input) :
      run S g A w = (run S g A (raw i) && run S g A p) := by
    simpa [bin, ha] using reads2_eval hg hw.1 hw.2 hreadp hpne.symm A
  have hptrue (j : Input) (hj : j ∈ J) : run S g {j} p = true := by
    have hij := (Finset.ne_of_mem_erase hj).symm
    have h := (raw_reader_detects hg hs (Finset.mem_univ i) (Finset.mem_univ j) hij honly).2
    rw [hAnd] at h
    simp [run_raw hg] at h
    exact (run_agrees_below_reader hg honly hp hpne {j}).symm.trans h
  obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.mp (show 1 < J.card by omega)
  have hpS : p ∈ S := by
    rcases hf w hw.1 p hreadp with h | ⟨a,e⟩
    · exact h
    · have h₁ := hptrue j hj
      have h₂ := hptrue l hl
      rw [← e, run_raw hg] at h₁ h₂
      have eq₁ : a = j := by simpa using h₁
      have eq₂ : a = l := by simpa using h₂
      exact (hjl (eq₁.symm.trans eq₂)).elim
  have hpo : p ≠ o := fun e => Bool.noConfusion
    ((hptrue j hj).symm.trans (e ▸ hs.1 j (Finset.mem_univ j)))
  have hzW (A : Finset Input) (hA : A ⊆ J) : run S g A w = false := by
    rw [hAnd, run_raw hg]
    simp [show i ∉ A from fun hi => Finset.notMem_erase i Finset.univ (hA hi)]
  have hwo : w ≠ o := by
    intro e
    have hpair : {j,l} ⊆ J := by
      intro a ha
      simp at ha
      rcases ha with rfl|rfl
      · exact hj
      · exact hl
    exact Bool.noConfusion ((hzW {j,l} hpair).symm.trans (e ▸ hss.2 j hj l hl hjl))
  obtain ⟨v, hv⟩ := gate_readers_nonempty hg hs hmin hw.1 hwo
  have hvg := mem_readers.mp hv
  have hwv : w < v := hvg.2.elim (fun he => he ▸ (hg v hvg.1).2.1)
    (fun he => he ▸ (hg v hvg.1).2.2)
  have hvp : ¬reads g v p := by
    intro h
    apply no_dominated_reader hg hs hmin hvg.1 hvg.2 h (ne_of_gt hp)
    intro A _
    rw [hAnd]
    cases run S g A (raw i) <;> simp
  let D : Finset ℕ := {w,v}
  let r (d : ℕ) := if d = w then 1 else readerAlias g v w
  have hr : ∀ d ∈ D, r d < d := by
    intro d hd
    have h : d = w ∨ d = v := by simpa [D] using hd
    rcases h with rfl | rfl
    · have := (hg _ hw.1).1
      simp [r]
      omega
    · simpa [r, ne_of_gt hwv] using readerAlias_lt (r := w) hg hvg.1
  have halias : ∀ A ⊆ J, ∀ d ∈ D, run S g A d = run S g A (r d) := by
    intro A hA d hd
    have h : d = w ∨ d = v := by simpa [D] using hd
    rcases h with rfl | rfl
    · simp [r, hzW A hA, run_one hg]
    · simpa [r, ne_of_gt hwv] using readerAlias_eq hg hvg.1 hvg.2 (hzW A hA)
  by_cases hex : ∃ t ∈ S, t ∉ D ∧ reads g t p
  · obtain ⟨t, ht, htd, htp⟩ := hex
    obtain ⟨q, hq, hargs, _⟩ := bin_for_read hg ht htp ∅
    have hqgood := hf t ht q (hargs.elim (fun h => .inr h.2) (fun h => .inl h.1))
    have hzero := run_empty_false_of_no_fixed hg hf hqgood
    let b := if isAnd g t then q else p
    let rr (d : ℕ) := if d = t then b else r d
    have hcard := card_delete_le hg hss (D := insert t D) (r := rr)
      (by
        intro d hd
        have hh : d = t ∨ d = w ∨ d = v := by simpa [D] using hd
        rcases hh with rfl | rfl | rfl
        · exact ht
        · exact hw.1
        · exact hvg.1)
      (by
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · have hpt : p < d := htp.elim (fun h => h ▸ (hg d ht).2.1) (fun h => h ▸ (hg d ht).2.2)
          simp only [rr, ite_true, b]
          split
          · exact hq
          · exact hpt
        · simpa [rr, show d ≠ t from fun e => htd (e ▸ hd)] using hr d hd)
      (by
        intro A hA d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · have hle : run S g A q ≤ run S g A p := by
            rcases A.eq_empty_or_nonempty with e | ⟨m, hm⟩
            · simp [e, hzero]
            · have h := run_mono hg (Finset.singleton_subset_iff.mpr hm) p
              rw [hptrue m (hA hm)] at h
              cases e : run S g A p
              · exact ((by decide : ¬((true : Bool) ≤ false)) (e ▸ h)).elim
              · cases run S g A q <;> decide
          have hev := bin_for_read hg ht htp A
          have hv : run S g A d = bin (isAnd g d) (run S g A p) (run S g A q) := by
            obtain ⟨q', _, ha', hv⟩ := hev
            have hq' : q' = q := by rcases hargs with ⟨a,b⟩ | ⟨a,b⟩ <;>
                rcases ha' with ⟨c,d⟩ | ⟨c,d⟩ <;> omega
            simpa [hq'] using hv
          rw [hv]
          cases hop : isAnd g d <;> cases e₁ : run S g A q <;> cases e₂ : run S g A p <;>
            simp [rr, b, hop, bin, e₁, e₂] at hle ⊢ <;> exact (by decide : ¬((true : Bool) ≤ false)) hle
        · simpa [rr, show d ≠ t from fun e => htd (e ▸ hd)] using halias A hA d hd) hk
    have hD : D.card = 2 := by simp [D, ne_of_lt hwv]
    rw [Finset.card_insert_of_notMem htd, hD] at hcard
    omega
  · let f := substGate D (chase D r hr) g
    let T := S \ D
    have hh : Good 10 T f := chase_good hg hr
    have ht : solves T f (chase D r hr o) J := solves_chase hg hss hr halias
    have hD : D.card = 2 := by simp [D, ne_of_lt hwv]
    have hDS : D ⊆ S := by
      intro d hd
      have : d = w ∨ d = v := by simpa [D] using hd
      rcases this with rfl|rfl
      · exact hw.1
      · exact hvg.1
    have hct : T.card ≤ k := by
      change (S \ D).card ≤ k
      rw [card_subst hDS, hD]
      omega
    have hmin' : readerBound J T.card := fun U ff oo hgg hss => hct.trans (hk U ff oo hgg hss)
    have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨hpS, by
      simp [D, ne_of_lt hp, ne_of_lt (hp.trans hwv)]⟩
    have hrp : ∀ d ∈ D, r d ≠ p := by
      have hp1 : 1 ≠ p := by have := (hg _ hpS).1; omega
      intro d hd
      have he : d = w ∨ d = v := by simpa [D] using hd
      rcases he with rfl | rfl
      · simpa [r] using hp1
      · simp only [r, ne_of_gt hwv, ite_false, readerAlias]
        split
        · exact hp1
        · split
          · exact fun e => hvp (.inr e)
          · exact fun e => hvp (.inl e)
    have hpo' := (chase_ne_of_aliases_ne hr hrp hpo.symm).symm
    obtain ⟨u, hu⟩ := gate_readers_nonempty hh ht hmin' hpT hpo'
    obtain ⟨huT, huR⟩ := mem_readers.mp hu
    obtain ⟨huS, huD⟩ := Finset.mem_sdiff.mp huT
    have hua : ¬reads g u p := fun h => hex ⟨u,huS,huD,h⟩
    have hlp := chase_ne_of_aliases_ne hr hrp (show left g u ≠ p from fun e => hua (.inl e))
    have hrp' := chase_ne_of_aliases_ne hr hrp (show right g u ≠ p from fun e => hua (.inr e))
    apply huR.elim
    · simpa [left, f, substGate, redirect_chase] using hlp
    · simpa [right, f, substGate, redirect_chase] using hrp'

theorem raw_readers_exactly_two {S g o i k}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hmin : readerBound Finset.univ S.card)
    (hf : ∀ v ∈ S, ∀ r, reads g v r → r ∈ S ∨ ∃ i : Input, raw i = r)
    (hm : ∀ v ∈ S, isAnd g v = false →
      (support S g (left g v) = ∅ ↔ support S g (right g v) = ∅))
    (hk : readerBound (Finset.univ.erase i) k) (hbudget : S.card ≤ k + 2) :
    (readers S g (raw i)).card = 2 ∧ ∀ w ∈ readers S g (raw i), isAnd g w = false := by
  have h2 : (readers S g (raw i)).card ≤ 2 := by
    have h := raw_readers_card hg hs hk
    omega
  have hpos : 0 < (readers S g (raw i)).card := Finset.card_pos.mpr
    (raw_reader_nonempty hg hs (Finset.mem_univ i) (by simp))
  have hone : (readers S g (raw i)).card ≠ 1 := by
    intro h
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h
    cases ha : isAnd g w
    · exact raw_reader_or_not_unique hg hs hmin hf hm hw ha
    · exact raw_reader_and_not_unique hg hs hmin hf hw ha hk hbudget
  refine ⟨by omega, ?_⟩
  intro w hw
  cases ha : isAnd g w
  · rfl
  · have h := raw_and_at_most_one hg hs hmin (by simp) hw ha hk hbudget
    omega

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

private theorem min_active_operand {S g o I w r} (hg : Good 10 S g) (hs : solves S g o I)
    (hmin : readerBound I S.card) (hw : w ∈ S) (hr : reads g w r) (hn : r ∉ S) :
    ∃ i ∈ I, raw i = r := by
  by_contra h
  have fixed (A : Finset Input) (hA : A ⊆ I) : run S g A r = decide (r = 0) := by
    unfold run
    rw [vout hn]
    simp [seed,show ¬ ∃ i ∈ A, raw i = r from fun ⟨i,hi,he⟩ => h ⟨i,hA hi,he⟩]
  obtain ⟨t,ht,he,_⟩ := bin_for_read hg hw hr ∅
  have eval (A : Finset Input) :
      run S g A w = bin (isAnd g w) (run S g A r) (run S g A t) := by
    rw [run_gate hg hw]
    rcases he with ⟨hl,hh⟩ | ⟨hl,hh⟩
    · rw [hl,hh]
    · rw [hl,hh]
      cases isAnd g w <;> simp [bin,Bool.and_comm,Bool.or_comm]
  let b := decide (r = 0)
  let a := if b = isAnd g w then t else if b then 0 else 1
  have ha : a < w := by
    have := (hg w hw).1
    dsimp [a]
    split_ifs <;> omega
  have hcard := card_delete_le hg hs (D := {w}) (r := fun _ => a) (by simpa)
    (fun _ hd => (Finset.mem_singleton.mp hd).symm ▸ ha)
    (by
      intro A hA d hd
      have hd := Finset.mem_singleton.mp hd
      subst d
      rw [eval,fixed A hA]
      change bin (isAnd g w) b (run S g A t) = run S g A a
      cases hb : b <;> cases ho : isAnd g w <;> simp [a,hb,ho,bin,run_zero hg,run_one hg])
    hmin
  simp at hcard

private theorem seven_min_bound {S g o I} (hg : Good 10 S g) (hs : solves S g o I)
    (hI : I.card = 7) (hmin : readerBound I S.card)
    (hSix : ∀ J : Finset Input, J.card = 6 → readerBound J 13) :
    15 ≤ S.card := by
  have ho := solves_output_mem hg hs (by omega)
  let NE : S.Nonempty := ⟨o,ho⟩
  let w := S.min' NE
  have hw : w ∈ S := Finset.min'_mem S NE
  have hleft : left g w ∉ S := fun h => (not_le_of_gt (hg w hw).2.1) (Finset.min'_le S _ h)
  have hright : right g w ∉ S := fun h => (not_le_of_gt (hg w hw).2.2) (Finset.min'_le S _ h)
  obtain ⟨i,hi,hli⟩ := min_active_operand hg hs hmin hw (.inl rfl) hleft
  obtain ⟨j,hj,hrj⟩ := min_active_operand hg hs hmin hw (.inr rfl) hright
  have hij : i ≠ j := by
    intro e
    subst j
    exact no_duplicate_operands hg hs hmin hw (hli.symm.trans hrj)
  have hwread : w ∈ readers S g (raw i) := mem_readers.mpr ⟨hw,.inl hli.symm⟩
  have htwo : 2 ≤ (readers S g (raw i)).card := by
    by_contra hh
    have hle : (readers S g (raw i)).card ≤ 1 := by omega
    have hsingle := Finset.card_le_one.mp hle
    have honly : readers S g (raw i) = {w} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hwread,fun t ht => hsingle t ht w hwread⟩
    cases hOp : isAnd g w
    · have hf := (raw_reader_detects hg hs hi hj hij honly).1
      rw [run_gate hg hw,hOp,← hli,← hrj,run_raw hg,run_raw hg] at hf
      simp [bin,hij] at hf
    · have hje : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
      have hc : 0 < ((I.erase i).erase j).card := by
        rw [Finset.card_erase_of_mem hje,Finset.card_erase_of_mem hi,hI]
        decide
      obtain ⟨k,hk⟩ := Finset.card_pos.mp hc
      obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hk
      obtain ⟨hki,hk⟩ := Finset.mem_erase.mp hk
      have hf := (raw_reader_detects hg hs hi hk hki.symm honly).2
      rw [run_gate hg hw,hOp,← hli,← hrj,run_raw hg,run_raw hg] at hf
      simp [bin,hij.symm,hkj.symm] at hf
  have hcard : (I.erase i).card = 6 := by rw [Finset.card_erase_of_mem hi,hI]
  have h := raw_readers_card hg hs (hSix _ hcard)
  omega

theorem seven_bound_from_six
    (hSix : ∀ J : Finset Input, J.card = 6 → readerBound J 13)
    {I : Finset Input} (hI : I.card = 7) : readerBound I 15 := by
  classical
  intro S g o hg hs
  let P (k : ℕ) := ∃ (T : Finset ℕ) (f : Gates) (v : ℕ),
    Good 10 T f ∧ solves T f v I ∧ T.card = k
  have hex : ∃ k, P k := ⟨S.card,S,g,o,hg,hs,rfl⟩
  obtain ⟨T,f,v,ht,hsolve,hcard⟩ := Nat.find_spec hex
  have hmin : readerBound I T.card := by
    intro U u p hu hsu
    rw [hcard]
    exact Nat.find_min' hex ⟨U,u,p,hu,hsu,rfl⟩
  exact (seven_min_bound ht hsolve hI hmin hSix).trans (hmin S g o hg hs)

theorem solves_seven_bound_independent {S g o I} (hg : Good 10 S g) (h : solves S g o I)
    (hc : I.card = 7) : 15 ≤ S.card :=
  seven_bound_from_six (fun _ hj _ _ _ ht hs => solves_six_bound ht hs hj) hc S g o hg h

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown
open PEqualNP.Outside.L_meta_18830_not.Rewrites

private theorem raw_pair_eval {S g q i j} (hg : Good 10 S g)
    (hq : q ∈ S) (hop : isAnd g q = false) (hqi : reads g q (raw i))
    (hqj : reads g q (raw j)) (hij : i ≠ j) (A : Finset Input) :
    run S g A q = (run S g A (raw i) || run S g A (raw j)) := by
  rw [reads2_eval hg hq hqi hqj (fun h => hij (raw_injective h)), hop]
  rfl

theorem raw_pair_unique_or_reader {S g o I q i j k}
    (hg : Good 10 S g) (hs : solves S g o I) (hmin : readerBound I S.card)
    (hI : 4 ≤ I.card) (hi : i ∈ I) (hij : i ≠ j)
    (hq : q ∈ S) (hop : isAnd g q = false) (hqi : reads g q (raw i))
    (hqj : reads g q (raw j))
    (hicard : (readers S g (raw i)).card = 2) (hjcard : (readers S g (raw j)).card = 2)
    (hrawOR : ∀ w ∈ readers S g (raw j), isAnd g w = false)
    (hk7 : readerBound (I.erase i) (k + 2)) (hk6 : readerBound ((I.erase i).erase j) k)
    (hbudget : S.card ≤ k + 4) :
    ∃ v ∈ readers S g q, isAnd g v = false ∧ ∀ w ∈ readers S g q, w = v := by
  classical
  let D := readers S g (raw i)
  let r := fun w => readerAlias g w (raw i)
  have hD : D ⊆ S := fun w hw => (mem_readers.mp hw).1
  have hr : ∀ d ∈ D, r d < d := fun d hd => readerAlias_lt hg (hD hd)
  let ch := chase D r hr
  let T := S \ D
  let f := substGate D ch g
  let p := ch o
  have hqD : q ∈ D := mem_readers.mpr ⟨hq, hqi⟩
  have haj (A : Finset Input) := raw_pair_eval hg hq hop hqi hqj hij A
  have hrawD (b : Input) : raw b ∉ D := fun h => by
    have h10 := (hg _ (hD h)).1
    have hb := b.isLt
    dsimp [raw] at h10
    omega
  have hrq : r q = raw j := by
    obtain ⟨t, _, he, _⟩ := bin_for_read hg hq hqi ∅
    have hn : raw i ≠ raw j := fun h => hij (raw_injective h)
    rcases he with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
    · have hright := hqj.resolve_left (fun he => hn (hl.symm.trans he))
      simp [r, readerAlias, hop, hl, hright]
    · have hleft := hqj.resolve_right (fun he => hn (hr'.symm.trans he))
      simp only [r, readerAlias, hop, Bool.false_eq_true, ite_false, hleft, ite_eq_right (Ne.symm hn)]
  have hch_out {w : ℕ} (hw : w ∉ D) : ch w = w := by
    simp [ch, chase, hw]
  have hchq : ch q = raw j := by
    change chase D r hr q = raw j
    conv_lhs => rw [chase, dite_eq_left hqD]
    change ch (r q) = raw j
    rw [hrq, hch_out (hrawD j)]
  have hsol : solves T f p (I.erase i) := by
    refine solves_chase hg (solves_subset hs (Finset.erase_subset i I)) hr ?_
    intro A hA w hw
    have hnot : i ∉ A := fun h => (Finset.notMem_erase i I) (hA h)
    exact readerAlias_eq hg (hD hw) (mem_readers.mp hw).2 (by simp [run_raw hg, hnot])
  have hgood : Good 10 T f := chase_good hg hr
  have hTCard : T.card = k + 2 := by
    have hlow := hk7 T f p hgood hsol
    have hsplit := Finset.card_sdiff_add_card_eq_card hD
    change T.card + D.card = S.card at hsplit
    change D.card = 2 at hicard
    omega
  have hminT : readerBound (I.erase i) T.card := by rw [hTCard]; exact hk7
  have hI3 : 3 ≤ (I.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  have hvq (v : ℕ) (hv : v ∈ readers S g q) (b : Input) (hb : b = i ∨ b = j) :
      v ∉ readers S g (raw b) := by
    intro h
    apply no_dominated_reader hg hs hmin (mem_readers.mp hv).1
      (mem_readers.mp h).2 (mem_readers.mp hv).2
    · intro e
      have h10 := (hg q hq).1
      have hb := b.isLt
      dsimp [raw] at e
      omega
    · intro A _
      rw [haj]
      rcases hb with e | e
      · rw [e]; cases run S g A (raw i) <;> simp
      · rw [e]; cases run S g A (raw j) <;> simp
  have hvTo (v : ℕ) (hv : v ∈ readers S g q) : v ∈ readers T f (raw j) := by
    have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨(mem_readers.mp hv).1, hvq v hv i (Or.inl rfl)⟩
    refine mem_readers.mpr ⟨hvT, ?_⟩
    have hvread := (mem_readers.mp hv).2
    rcases hvread with hl | hr'
    · exact Or.inl (by change redirect D ch (left g v) = raw j; rw [hl]; simp [redirect, hqD, hchq])
    · exact Or.inr (by change redirect D ch (right g v) = raw j; rw [hr']; simp [redirect, hqD, hchq])
  have hqo : q ≠ o := by
    intro e
    have hn := hs.1 i hi
    rw [← e, haj] at hn
    simp [run_raw hg] at hn
  obtain ⟨v, hv⟩ := gate_readers_nonempty hg hs hmin hq hqo
  have hother : ∃ t ∈ readers S g (raw j), t ≠ q := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (readers S g (raw j)).card)
    by_cases h : a = q
    · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨t, ht, htq⟩ := hother
  have htD : t ∉ D := by
    intro htD
    have htS := (mem_readers.mp ht).1
    have htEq (A : Finset Input) : run S g A t = run S g A q :=
      (raw_pair_eval hg htS (hrawOR t ht) (mem_readers.mp htD).2 (mem_readers.mp ht).2 hij A).trans
        (haj A).symm
    have dup {u w : ℕ} (hw : w ∈ S) (huw : u < w)
        (he : ∀ A : Finset Input, run S g A w = run S g A u) : False := by
      have hdel := card_delete_le hg hs (D := {w}) (r := fun _ => u) (by simpa)
        (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ huw)
        (fun A _ d hd => (Finset.mem_singleton.mp hd).symm ▸ he A) hmin
      simp at hdel
    rcases lt_or_gt_of_ne htq with h | h
    · exact dup hq h (fun A => (htEq A).symm)
    · exact dup htS h htEq
  have htTo : t ∈ readers T f (raw j) := by
    refine mem_readers.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_readers.mp ht).1, htD⟩, ?_⟩
    rcases (mem_readers.mp ht).2 with hl | hr'
    · exact Or.inl (by change redirect D ch (left g t) = raw j; rw [hl]; simp [redirect, hrawD])
    · exact Or.inr (by change redirect D ch (right g t) = raw j; rw [hr']; simp [redirect, hrawD])
  have htne (w : ℕ) (hw : w ∈ readers S g q) : t ≠ w := by
    intro e
    exact hvq w hw j (Or.inr rfl) (e ▸ ht)
  have htwo : 1 < (readers T f (raw j)).card :=
    Finset.one_lt_card.mpr ⟨t, htTo, v, hvTo v hv, htne v hv⟩
  have hvOr : isAnd g v = false := by
    cases hh : isAnd g v
    · rfl
    · have hh' : isAnd f v = true := hh
      have hle := raw_and_at_most_one hgood hsol hminT hI3 (hvTo v hv) hh' hk6 hTCard.le
      omega
  refine ⟨v, hv, hvOr, ?_⟩
  intro w hw
  by_contra hne
  have hthree : ({t,v,w} : Finset ℕ) ⊆ readers T f (raw j) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with e | e | e
    · exact e.symm ▸ htTo
    · exact e.symm ▸ hvTo v hv
    · exact e.symm ▸ hvTo w hw
  have hcard := Finset.card_le_card hthree
  simp [htne v hv, htne w hw, Ne.symm hne] at hcard
  have hbound := raw_readers_card hgood hsol (i := j) hk6
  omega

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

private theorem order_of_two_reads {g : Gates} {w a b : ℕ} (ha : reads g w a)
    (hb : reads g w b) (hab : a ≠ b) :
    (left g w = a ∧ right g w = b) ∨ (left g w = b ∧ right g w = a) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.symm.trans hb)).elim
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨hb, ha⟩
  · exact (hab (ha.symm.trans hb)).elim

private theorem or_alias_when_false {S : Finset ℕ} {g : Gates} {w r : ℕ} {i j : Input}
    (hg : Good 10 S g) (hw : w ∈ readers S g r) (hop : isAnd g w = false)
    (hr : ∀ A : Finset Input, i ∉ A → j ∉ A → run S g A r = false) :
    ∃ t < w, ∀ A : Finset Input, i ∉ A → j ∉ A → run S g A w = run S g A t := by
  obtain ⟨hwS, hread⟩ := mem_readers.mp hw
  rcases hread with h | h
  · refine ⟨right g w, (hg w hwS).2.2, fun A hi hj => ?_⟩
    simp [run_gate hg hwS A, bin, hop, h, hr A hi hj]
  · refine ⟨left g w, (hg w hwS).2.1, fun A hi hj => ?_⟩
    simp [run_gate hg hwS A, bin, hop, h, hr A hi hj]

theorem four_or_aliases {S : Finset ℕ} {g : Gates} {i j : Input}
    (hg : Good 10 S g) (hij : i ≠ j)
    (hi : (readers S g (raw i)).card = 2) (hj : (readers S g (raw j)).card = 2)
    (hOr : ∀ w ∈ readers S g (raw i) ∪ readers S g (raw j), isAnd g w = false)
    (hUnique : ∀ u ∈ S, ∀ v ∈ S, isAnd g u = false → isAnd g v = false →
      ((left g u = left g v ∧ right g u = right g v) ∨
        (left g u = right g v ∧ right g u = left g v)) → u = v)
    (hConsumer : ∀ q ∈ readers S g (raw i), q ∈ readers S g (raw j) →
      ∃ w ∈ readers S g q, isAnd g w = false)
    (hNoAbsorb : ∀ q ∈ readers S g (raw i), q ∈ readers S g (raw j) →
      ∀ w ∈ readers S g q, w ∉ readers S g (raw i) ∪ readers S g (raw j)) :
    ∃ D : Finset ℕ, D ⊆ S ∧ D.card = 4 ∧
      ∀ w ∈ D, isAnd g w = false ∧
        ∃ r < w, ∀ A : Finset Input, i ∉ A → j ∉ A → run S g A w = run S g A r := by
  let I := readers S g (raw i)
  let J := readers S g (raw j)
  have hne : raw i ≠ raw j := fun h => hij (raw_injective h)
  have hsub : I ∪ J ⊆ S := fun w hw =>
    (Finset.mem_union.mp hw).elim (fun h => (mem_readers.mp h).1) (fun h => (mem_readers.mp h).1)
  have hdel : ∀ w ∈ I ∪ J, isAnd g w = false ∧
      ∃ r < w, ∀ A : Finset Input, i ∉ A → j ∉ A → run S g A w = run S g A r := by
    intro w hw
    refine ⟨hOr w hw, ?_⟩
    rcases Finset.mem_union.mp hw with hw' | hw'
    · exact or_alias_when_false hg hw' (hOr w hw) (fun A h _ => by simp [run_raw hg, h])
    · exact or_alias_when_false hg hw' (hOr w hw) (fun A _ h => by simp [run_raw hg, h])
  by_cases hd : Disjoint I J
  · refine ⟨I ∪ J, hsub, ?_, hdel⟩
    rw [Finset.card_union_of_disjoint hd, hi, hj]
  · obtain ⟨q, hqi, hqj⟩ := Finset.not_disjoint_iff.mp hd
    have hqOr := hOr q (Finset.mem_union_left J hqi)
    have hqI := mem_readers.mp hqi
    have hqJ := mem_readers.mp hqj
    have hqOrder := order_of_two_reads hqI.2 hqJ.2 hne
    have hcommon : I ∩ J = {q} := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hui, huj⟩
        have huI := mem_readers.mp hui
        have huJ := mem_readers.mp huj
        have huOr := hOr u (Finset.mem_union_left J hui)
        apply hUnique u huI.1 q hqI.1 huOr hqOr
        have huOrder := order_of_two_reads huI.2 huJ.2 hne
        rcases huOrder with ⟨hul, hur⟩ | ⟨hul, hur⟩ <;>
          rcases hqOrder with ⟨hql, hqr⟩ | ⟨hql, hqr⟩
        · exact Or.inl ⟨hul.trans hql.symm, hur.trans hqr.symm⟩
        · exact Or.inr ⟨hul.trans hqr.symm, hur.trans hql.symm⟩
        · exact Or.inr ⟨hul.trans hqr.symm, hur.trans hql.symm⟩
        · exact Or.inl ⟨hul.trans hql.symm, hur.trans hqr.symm⟩
      · rintro rfl
        exact ⟨hqi, hqj⟩
    have hthree : (I ∪ J).card = 3 := by
      have h := Finset.card_union_add_card_inter I J
      rw [hcommon, Finset.card_singleton, hi, hj] at h
      omega
    obtain ⟨w, hw, hwOr⟩ := hConsumer q hqi hqj
    have hwS := (mem_readers.mp hw).1
    have hwnew := hNoAbsorb q hqi hqj w hw
    have hqFalse (A : Finset Input) (hiA : i ∉ A) (hjA : j ∉ A) :
        run S g A q = false := by
      rcases hqOrder with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
        simp [run_gate hg hqI.1 A, bin, hqOr, hl, hr, run_raw hg, hiA, hjA]
    refine ⟨insert w (I ∪ J), ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hwS
      · exact hsub hv
    · rw [Finset.card_insert_of_notMem hwnew, hthree]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨hwOr, or_alias_when_false hg hw hwOr hqFalse⟩
      · exact hdel v hv

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown
open PEqualNP.Outside.L_meta_18830_not.Rewrites

private theorem eval_chase_le {H S D g r} {x : ℕ → Bool} (hg : Good H S g)
    (hr : ∀ d ∈ D, r d < d)
    (hAlias : ∀ d ∈ D, val S g x d ≤ val S g x (r d)) (w : ℕ) :
    val S g x w ≤ val (S \ D) (substGate D (chase D r hr) g) x (chase D r hr w) := by
  have hLe (d : ℕ) : val S g x d ≤ val S g x (chase D r hr d) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd : d ∈ D
      · rw [chase, dite_eq_left hd]
        exact (hAlias d hd).trans (ih _ (hr _ hd))
      · rw [chase, dite_eq_right hd]
  simpa only [redirect_chase] using
    eval_subst_le hg (fun d hd => ⟨chase_lt hr hd, chase_retained hr d⟩)
      (fun d _ => hLe d) w

theorem and_support_difference {S : Finset ℕ} {g : Gates} {o w a b : ℕ}
    (hg : Good 10 S g) (hs : solves S g o Finset.univ) (hsize : S.card ≤ 17)
    (haliases : ∀ i j : Input, i ≠ j →
      ∃ D : Finset ℕ, D ⊆ S ∧ D.card = 4 ∧
        ∀ v ∈ D, isAnd g v = false ∧
          ∃ r < v, ∀ A : Finset Input, i ∉ A → j ∉ A → run S g A v = run S g A r)
    (hw : w ∈ S) (hand : isAnd g w = true)
    (hargs : (left g w = a ∧ right g w = b) ∨ (left g w = b ∧ right g w = a)) :
    3 ≤ (support S g a \ support S g b).card := by
  classical
  by_contra hsmall
  obtain ⟨K, hK, _, hKcard⟩ :=
    Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (support S g a \ support S g b))
      (show (support S g a \ support S g b).card ≤ 2 by omega)
      (show 2 ≤ (Finset.univ : Finset Input).card by decide)
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hKcard
  obtain ⟨D, hD, hDcard, hDalias⟩ := haliases i j hij
  have hwD : w ∉ D := fun h => Bool.noConfusion (hand.symm.trans (hDalias w h).1)
  let E := insert w D
  have hE : E ⊆ S := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hw
    · exact hD hv
  have hEcard : E.card = 5 := by
    rw [show E = insert w D from rfl, Finset.card_insert_of_notMem hwD, hDcard]
  let I := Finset.univ \ ({i, j} : Finset Input)
  have hIcard : I.card = 6 := by
    rw [show I = Finset.univ \ {i, j} from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    norm_num [Finset.card_pair hij, Input]
  have hI (k : Input) (hk : k ∈ I) : k ≠ i ∧ k ≠ j := by
    simpa [I] using hk
  have heval (A : Finset Input) : run S g A w = (run S g A a && run S g A b) := by
    rw [run_gate hg hw A, hand, bin]
    rcases hargs with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp [hl, hr]
    · simp [hl, hr, Bool.and_comm]
  have haLt : a < w := by
    rcases hargs with ⟨hl, _⟩ | ⟨_, hr⟩
    · rw [← hl]
      exact (hg w hw).2.1
    · rw [← hr]
      exact (hg w hw).2.2
  have haLe (A : Finset Input) : run S g A w ≤ run S g A a := by
    rw [heval A]
    cases run S g A a <;> simp
  have haEq (k : Input) (hk : k ∈ I) : run S g {k} w = run S g {k} a := by
    rw [heval]
    by_cases ha : run S g {k} a = true
    · have hb : run S g {k} b = true := by
        apply mem_support.mp
        by_contra hnb
        have hmem := hK (Finset.mem_sdiff.mpr ⟨mem_support.mpr ha, hnb⟩)
        exact (Finset.mem_sdiff.mp hk).2 hmem
      simp [ha, hb]
    · have hfalse : run S g {k} a = false := Bool.eq_false_iff.mpr ha
      simp [hfalse]
  have hLocal : ∀ v ∈ E, ∃ r < v,
      (∀ k ∈ I, run S g {k} v = run S g {k} r) ∧
      (∀ k ∈ I, ∀ l ∈ I, run S g {k, l} v ≤ run S g {k, l} r) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨a, haLt, haEq, fun k _ l _ => haLe {k, l}⟩
    · obtain ⟨_, r, hlt, heq⟩ := hDalias v hv
      refine ⟨r, hlt, ?_, ?_⟩
      · intro k hk
        obtain ⟨hki, hkj⟩ := hI k hk
        exact heq {k} (by simpa [eq_comm] using hki) (by simpa [eq_comm] using hkj)
      · intro k hk l hl
        obtain ⟨hki, hkj⟩ := hI k hk
        obtain ⟨hli, hlj⟩ := hI l hl
        exact le_of_eq (heq {k, l} (by simp [Ne.symm hki, Ne.symm hli])
          (by simp [Ne.symm hkj, Ne.symm hlj]))
  let r (v : ℕ) : ℕ := if hv : v ∈ E then Classical.choose (hLocal v hv) else 0
  have hr (v : ℕ) (hv : v ∈ E) : r v < v ∧
      (∀ k ∈ I, run S g {k} v = run S g {k} (r v)) ∧
      (∀ k ∈ I, ∀ l ∈ I, run S g {k, l} v ≤ run S g {k, l} (r v)) := by
    simpa [r, hv] using Classical.choose_spec (hLocal v hv)
  have hrlt : ∀ v ∈ E, r v < v := fun v hv => (hr v hv).1
  have hs' : solves (S \ E) (substGate E (chase E r hrlt) g) (chase E r hrlt o) I := by
    constructor
    · intro k hk
      exact (eval_chase_eq hg hrlt (fun v hv => (hr v hv).2.1 k hk) o).trans
        (hs.1 k (Finset.mem_univ k))
    · intro k hk l hl hkl
      have hle := eval_chase_le hg hrlt (fun v hv => (hr v hv).2.2 k hk l hl) o
      have htrue : run S g {k, l} o = true :=
        hs.2 k (Finset.mem_univ k) l (Finset.mem_univ l) hkl
      rw [show val S g (seed {k,l}) o = true from htrue] at hle
      exact le_antisymm (Bool.le_true _) hle
  have hbound := solves_six_bound (chase_good hg hrlt) hs' hIcard
  rw [card_subst hE, hEcard] at hbound
  omega

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

noncomputable def darkAND (S : Finset ℕ) (g : Gates) (dark : ℕ → Prop) : Finset ℕ := by
  classical
  exact S.filter (fun w => dark w ∧ (g w).1 = true)

noncomputable def darkOR (S : Finset ℕ) (g : Gates) (dark : ℕ → Prop) : Finset ℕ := by
  classical
  exact S.filter (fun w => dark w ∧ (g w).1 = false)

theorem mem_darkAND {S g dark w} :
    w ∈ darkAND S g dark ↔ w ∈ S ∧ dark w ∧ (g w).1 = true := by
  classical
  simp [darkAND]

theorem mem_darkOR {S g dark w} :
    w ∈ darkOR S g dark ↔ w ∈ S ∧ dark w ∧ (g w).1 = false := by
  classical
  simp [darkOR]

theorem darkAND_pos {H S g dark o} (hg : Good H S g) (ho : o ∈ S)
    (hdo : dark o)
    (hleft : ∀ w ∈ darkOR S g dark, (g w).2.1 ∈ S ∧ dark (g w).2.1) :
    0 < (darkAND S g dark).card := by
  suffices h : ∀ w ∈ S, dark w → 0 < (darkAND S g dark).card from h o ho hdo
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hdark
    cases hb : (g w).1
    · obtain ⟨hS, hd⟩ := hleft w (mem_darkOR.mpr ⟨hw, hdark, hb⟩)
      exact ih _ (hg w hw).2.1 hS hd
    · exact Finset.card_pos.mpr ⟨w, mem_darkAND.mpr ⟨hw, hdark, hb⟩⟩

theorem darkAND_witness {H S g dark o} (hg : Good H S g) (ho : o ∈ S)
    (hdo : dark o)
    (hoperands : ∀ w ∈ darkOR S g dark,
      ((g w).2.1 ∈ S ∧ dark (g w).2.1) ∧ ((g w).2.2 ∈ S ∧ dark (g w).2.2))
    {x : ℕ → Bool} (hxo : val S g x o = true) :
    ∃ t ∈ darkAND S g dark, val S g x t = true := by
  suffices h : ∀ w ∈ S, dark w → val S g x w = true →
      ∃ t ∈ darkAND S g dark, val S g x t = true from h o ho hdo hxo
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hd hx
    cases hb : (g w).1
    · obtain ⟨⟨hl, hld⟩, ⟨hr, hrd⟩⟩ := hoperands w (mem_darkOR.mpr ⟨hw, hd, hb⟩)
      rw [vin hg hw, hb] at hx
      rcases Bool.or_eq_true_iff.mp hx with hxl | hxr
      · exact ih _ (hg w hw).2.1 hl hld hxl
      · exact ih _ (hg w hw).2.2 hr hrd hxr
    · exact ⟨w, mem_darkAND.mpr ⟨hw, hd, hb⟩, hx⟩

theorem darkAND_card_le {S g dark o}
    (hreader : ∀ w ∈ S, dark w → w ≠ o → ∃ t ∈ darkOR S g dark, crReads g t w) :
    (darkAND S g dark).card ≤ (darkOR S g dark).card + 1 := by
  classical
  let A := darkAND S g dark
  let O := darkOR S g dark
  let arg : ℕ × Bool → ℕ := fun p => if p.2 then (g p.1).2.2 else (g p.1).2.1
  have hd : Disjoint A O := by
    refine Finset.disjoint_left.mpr fun w ha hb => ?_
    have htrue := (mem_darkAND.mp ha).2.2
    have hfalse := (mem_darkOR.mp hb).2.2
    simp [htrue] at hfalse
  have hs : A ∪ O ⊆ insert o ((O ×ˢ Finset.univ).image arg) := by
    intro w hw
    by_cases hwo : w = o
    · simp [hwo]
    have hdark : w ∈ S ∧ dark w := by
      rcases Finset.mem_union.mp hw with ha | hb
      · exact ⟨(mem_darkAND.mp ha).1, (mem_darkAND.mp ha).2.1⟩
      · exact ⟨(mem_darkOR.mp hb).1, (mem_darkOR.mp hb).2.1⟩
    obtain ⟨t, ht, hr⟩ := hreader w hdark.1 hdark.2 hwo
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    rcases hr with hl | hr
    · exact ⟨(t, false), Finset.mem_product.mpr ⟨ht, Finset.mem_univ _⟩, by simpa [arg] using hl⟩
    · exact ⟨(t, true), Finset.mem_product.mpr ⟨ht, Finset.mem_univ _⟩, by simpa [arg] using hr⟩
  have hsub := Finset.card_le_card hs
  have hinsert := Finset.card_insert_le o ((O ×ˢ Finset.univ).image arg)
  have himage := Finset.card_image_le (s := O ×ˢ (Finset.univ : Finset Bool)) (f := arg)
  rw [Finset.card_union_of_disjoint hd] at hsub
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at himage
  change A.card ≤ O.card + 1
  omega

noncomputable def lightOR (S : Finset ℕ) (g : Gates) (dark : ℕ → Prop) : Finset ℕ := by
  classical
  exact S.filter (fun w => (g w).1 = false ∧ ¬ dark w)

theorem mem_lightOR {S g dark w} :
    w ∈ lightOR S g dark ↔ w ∈ S ∧ (g w).1 = false ∧ ¬ dark w := by
  classical
  simp [lightOR]

theorem lightOR_budget {S g dark o}
    (hreader : ∀ w ∈ S, dark w → w ≠ o → ∃ t ∈ darkOR S g dark, crReads g t w) :
    ((S.filter fun w => (g w).1 = true).card) +
      (lightOR S g dark).card +
      (darkAND S g dark).card ≤ S.card + 1 := by
  classical
  let A := S.filter (fun w => (g w).1 = true)
  let P := lightOR S g dark
  let Q := darkOR S g dark
  have hAP : Disjoint A P := by
    refine Finset.disjoint_left.mpr fun w ha hp => ?_
    have htrue := (Finset.mem_filter.mp ha).2
    have hfalse := (mem_lightOR.mp hp).2.1
    simp [htrue] at hfalse
  have hAPQ : Disjoint (A ∪ P) Q := by
    refine Finset.disjoint_left.mpr fun w hw hq => ?_
    obtain ⟨_, hdark, hfalse⟩ := mem_darkOR.mp hq
    rcases Finset.mem_union.mp hw with ha | hp
    · have htrue := (Finset.mem_filter.mp ha).2
      simp [htrue] at hfalse
    · exact (mem_lightOR.mp hp).2.2 hdark
  have hsub : A ∪ P ∪ Q ⊆ S := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · rcases Finset.mem_union.mp h with ha | hp
      · exact (Finset.mem_filter.mp ha).1
      · exact (mem_lightOR.mp hp).1
    · exact (mem_darkOR.mp h).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hAPQ, Finset.card_union_of_disjoint hAP] at hc
  have hbound := darkAND_card_le hreader
  change A.card + P.card + (darkAND S g dark).card ≤ S.card + 1
  change (darkAND S g dark).card ≤ Q.card + 1 at hbound
  omega

theorem separating_and {H S g o} (hg : Good H S g) {x y z : ℕ → Bool}
    (hraw : ∀ w ∉ S, z w = true → x w = true ∨ y w = true)
    (hxo : val S g x o = false) (hyo : val S g y o = false) (hzo : val S g z o = true) :
    ∃ w ∈ S, (g w).1 = true ∧
      ((val S g x (g w).2.1 = true ∧ val S g y (g w).2.1 = false ∧
        val S g y (g w).2.2 = true ∧ val S g x (g w).2.2 = false) ∨
      (val S g y (g w).2.1 = true ∧ val S g x (g w).2.1 = false ∧
        val S g x (g w).2.2 = true ∧ val S g y (g w).2.2 = false)) := by
  induction o using Nat.strong_induction_on with
  | ind o ih =>
    by_cases ho : o ∈ S
    · have left := (hg o ho).2.1
      have right := (hg o ho).2.2
      rw [vin hg ho] at hxo hyo hzo
      cases hop : (g o).1
      · simp only [hop, bin, Bool.false_eq_true, ite_false, Bool.or_eq_false_iff,
          Bool.or_eq_true_iff] at hxo hyo hzo
        rcases hzo with hl | hr
        · exact ih _ left hxo.1 hyo.1 hl
        · exact ih _ right hxo.2 hyo.2 hr
      · simp only [hop, bin, ite_true, Bool.and_eq_false_iff, Bool.and_eq_true] at hxo hyo hzo
        by_cases hl : val S g x (g o).2.1 = false ∧ val S g y (g o).2.1 = false
        · exact ih _ left hl.1 hl.2 hzo.1
        by_cases hr : val S g x (g o).2.2 = false ∧ val S g y (g o).2.2 = false
        · exact ih _ right hr.1 hr.2 hzo.2
        refine ⟨o, ho, hop, ?_⟩
        cases lx : val S g x (g o).2.1 <;> cases ly : val S g y (g o).2.1 <;>
          cases rx : val S g x (g o).2.2 <;> cases ry : val S g y (g o).2.2 <;>
          simp_all
    · rw [vout ho] at hxo hyo hzo
      rcases hraw o ho hzo with h | h <;> simp_all

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not.Counting

open Finset

variable {α : Type*} [DecidableEq α]

def orSlots (posOr : Finset α) : Finset (α × Bool) :=
  posOr ×ˢ univ

def rawSlots (posOr raw : Finset α) (arg : α × Bool → α) : Finset (α × Bool) :=
  (orSlots posOr).filter (fun s => arg s ∈ raw)

def rawPair (posOr raw : Finset α) (arg : α × Bool → α) : Finset α :=
  posOr.filter (fun w => arg (w, false) ∈ raw ∧ arg (w, true) ∈ raw)

theorem rawSlots_card (posOr raw : Finset α) (arg : α × Bool → α)
    (hreaders : ∀ w ∈ raw, ((orSlots posOr).filter (fun s => arg s = w)).card = 2) :
    (rawSlots posOr raw arg).card = 2 * raw.card := by
  rw [rawSlots, ← sum_card_fiberwise_eq_card_filter (orSlots posOr) raw arg]
  rw [sum_const_nat hreaders, Nat.mul_comm]

theorem large_count (posOr posAnd large raw : Finset α) (arg : α × Bool → α)
    (hraw : (rawSlots posOr raw arg).card = 16)
    (hlarge : large ⊆ posOr)
    (handOr : Disjoint posAnd posOr)
    (hsource : Disjoint (rawPair posOr raw arg ∪ posAnd) raw)
    (hread : ∀ w ∈ rawPair posOr raw arg ∪ posAnd,
      ∃ s ∈ orSlots posOr, arg s = w)
    (hendpoint : ∀ w ∈ large, (∃ b, arg (w, b) ∈ raw) →
      ∃ b, arg (w, b) ∈ posOr ∧ arg (w, b) ∉ raw ∧
        arg (w, b) ∉ rawPair posOr raw arg) :
    large.card + posAnd.card + 32 ≤ 3 * posOr.card := by
  let slots := orSlots posOr
  let pairs := rawPair posOr raw arg
  let endpoints := large.filter (fun w => ∃ b, arg (w, b) ∈ raw)
  let internal := large.filter (fun w => ¬ ∃ b, arg (w, b) ∈ raw)
  let readers := posOr.filter (fun w => ∃ b, arg (w, b) ∈ raw)
  let leftRaw := posOr.filter (fun w => arg (w, false) ∈ raw)
  let rightRaw := posOr.filter (fun w => arg (w, true) ∈ raw)
  have hsplit : endpoints.card + internal.card = large.card :=
    card_filter_add_card_filter_not _
  have hslots : slots.card = 2 * posOr.card := by simp [slots, orSlots, Nat.mul_comm]
  have hreaderUnion : readers = leftRaw ∪ rightRaw := by
    ext w
    simp only [readers, leftRaw, rightRaw, mem_filter, mem_union]
    constructor
    · rintro ⟨hw, b, hb⟩
      cases b
      · exact Or.inl ⟨hw, hb⟩
      · exact Or.inr ⟨hw, hb⟩
    · rintro (⟨hw, hb⟩ | ⟨hw, hb⟩)
      · exact ⟨hw, false, hb⟩
      · exact ⟨hw, true, hb⟩
  have hpairInter : pairs = leftRaw ∩ rightRaw := by
    ext w
    simp only [pairs, rawPair, leftRaw, rightRaw, mem_filter, mem_inter]
    tauto
  have hrawSides : (rawSlots posOr raw arg).card = leftRaw.card + rightRaw.card := by
    have hcount := sum_card_fiberwise_eq_card_filter (rawSlots posOr raw arg)
      (univ : Finset Bool) Prod.snd
    have hside (b : Bool) :
        ((rawSlots posOr raw arg).filter (fun s => s.2 = b)).card =
          (posOr.filter (fun w => arg (w, b) ∈ raw)).card := by
      let embed : α ↪ α × Bool := ⟨fun w => (w, b), fun _ _ h => congrArg Prod.fst h⟩
      have he : (rawSlots posOr raw arg).filter (fun s => s.2 = b) =
          (posOr.filter (fun w => arg (w, b) ∈ raw)).map embed := by
        ext ⟨w, c⟩
        constructor
        · intro hs
          simp only [rawSlots, orSlots, mem_filter, mem_product, mem_univ, and_true] at hs
          obtain ⟨⟨hw, hr⟩, rfl⟩ := hs
          exact mem_map.mpr ⟨w, mem_filter.mpr ⟨hw, hr⟩, rfl⟩
        · intro hs
          obtain ⟨u, hu, he⟩ := mem_map.mp hs
          change (u, b) = (w, c) at he
          rw [← he]
          simpa [rawSlots, orSlots] using hu
      rw [he, card_map]
    simp only [mem_univ, Fintype.sum_bool, hside] at hcount
    simpa [leftRaw, rightRaw, Nat.add_comm] using hcount.symm
  have hreaderCount : readers.card + pairs.card = 16 := by
    rw [hreaderUnion, hpairInter, card_union_add_card_inter, ← hrawSides, hraw]
  have hord : readers.card + internal.card ≤ posOr.card := by
    have hd : Disjoint readers internal := by
      rw [disjoint_left]
      intro w hw hi
      exact (mem_filter.mp hi).2 ((mem_filter.mp hw).2)
    rw [← card_union_of_disjoint hd]
    apply card_le_card
    intro w hw
    rcases mem_union.mp hw with h | h
    · exact (mem_filter.mp h).1
    · exact hlarge (mem_filter.mp h).1
  let paid := slots.filter (fun s => arg s ∈ pairs ∪ posAnd)
  let available := slots.filter (fun s => arg s ∉ raw ∧ arg s ∉ pairs ∪ posAnd)
  have hpaid : pairs.card + posAnd.card ≤ paid.card := by
    have hd : Disjoint pairs posAnd := by
      rw [disjoint_left]
      intro w hw ha
      exact (disjoint_left.mp handOr) ha ((mem_filter.mp hw).1)
    rw [← card_union_of_disjoint hd]
    apply card_le_card_of_surjOn arg
    intro w hw
    obtain ⟨s, hs, he⟩ := hread w hw
    exact ⟨s, mem_filter.mpr ⟨hs, he ▸ hw⟩, he⟩
  have havailable : endpoints.card ≤ available.card := by
    apply card_le_card_of_surjOn Prod.fst
    intro w hw
    obtain ⟨hw, hr⟩ := mem_filter.mp hw
    obtain ⟨b, hb, hn, hp⟩ := hendpoint w hw hr
    have ha : arg (w, b) ∉ posAnd := fun h => disjoint_left.mp handOr h hb
    refine ⟨(w, b), mem_filter.mpr ⟨?_, hn, ?_⟩, rfl⟩
    · exact mem_product.mpr ⟨hlarge hw, mem_univ _⟩
    · exact fun h => (mem_union.mp h).elim hp ha
  have hcapacity : (rawSlots posOr raw arg).card + paid.card + available.card ≤ slots.card := by
    have hd₁ : Disjoint (rawSlots posOr raw arg) paid := by
      rw [disjoint_left]
      intro s hr hp
      exact (disjoint_left.mp hsource) (mem_filter.mp hp).2 (mem_filter.mp hr).2
    have hd₂ : Disjoint (rawSlots posOr raw arg ∪ paid) available := by
      rw [disjoint_left]
      intro s hs ha
      have hn := (mem_filter.mp ha).2
      exact (mem_union.mp hs).elim (fun hr => hn.1 (mem_filter.mp hr).2)
        (fun hp => hn.2 (mem_filter.mp hp).2)
    rw [← card_union_of_disjoint hd₁, ← card_union_of_disjoint hd₂]
    apply card_le_card
    intro s hs
    rcases mem_union.mp hs with hs | hs
    · exact (mem_union.mp hs).elim (fun hr => (mem_filter.mp hr).1) (fun hp => (mem_filter.mp hp).1)
    · exact (mem_filter.mp hs).1
  omega

end PEqualNP.Outside.L_meta_18830_not.Counting

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown
open PEqualNP.Outside.L_meta_18830_not.Counting

noncomputable abbrev posOr (S : Finset ℕ) (g : Gates) : Finset ℕ :=
  lightOR S g (fun w => support S g w = ∅)

def posAnd (S : Finset ℕ) (g : Gates) : Finset ℕ :=
  S.filter (fun w => isAnd g w = true ∧ support S g w ≠ ∅)

def large (S : Finset ℕ) (g : Gates) : Finset ℕ :=
  S.filter (fun w => 4 ≤ (support S g w).card)

private def rawSet : Finset ℕ :=
  (Finset.univ : Finset Input).map ⟨raw, raw_injective⟩

private theorem rawSet_mem {r : ℕ} : r ∈ rawSet ↔ ∃ i : Input, raw i = r := by
  simp [rawSet]

private theorem rawSet_disj {S g} (hg : Good 10 S g) {w} (hw : w ∈ S) : w ∉ rawSet := by
  rintro hr
  obtain ⟨i,rfl⟩ := rawSet_mem.mp hr
  have := i.isLt
  have := (hg _ hw).1
  dsimp [raw] at *
  omega

private def slotArg (g : Gates) (s : ℕ × Bool) : ℕ :=
  if s.2 then right g s.1 else left g s.1

private theorem slot_read {g w r} : (∃ b, slotArg g (w,b) = r) ↔ reads g w r := by
  constructor
  · rintro ⟨b,hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

private theorem slot_support {S g} (hg : Good 10 S g) {r} (hr : r ∈ rawSet) :
    (support S g r).card = 1 := by
  obtain ⟨i,rfl⟩ := rawSet_mem.mp hr
  simp [support_raw hg]

private theorem support_subset_or {S g w r} (hg : Good 10 S g) (hw : w ∈ S)
    (ho : isAnd g w = false) (hr : reads g w r) :
    support S g r ⊆ support S g w := by
  rw [support_or hg hw ho]
  rcases hr with h | h
  · rw [h]
    exact Finset.subset_union_left
  · rw [h]
    exact Finset.subset_union_right

private theorem posOr_of_consumer {S g w r} (hg : Good 10 S g)
    (hw : w ∈ S) (ho : isAnd g w = false) (hr : reads g w r) (hp : support S g r ≠ ∅) :
    w ∈ posOr S g := by
  have hs := support_subset_or hg hw ho hr
  refine mem_lightOR.mpr ⟨hw,ho,?_⟩
  intro hz
  rw [hz] at hs
  exact hp (Finset.subset_empty.mp hs)

private theorem raw_slot_card {S g} (hg : Good 10 S g)
    (hcount : ∀ i : Input, (readers S g (raw i)).card = 2)
    (hop : ∀ (i : Input) w, w ∈ readers S g (raw i) → isAnd g w = false)
    (hne : ∀ w ∈ S, left g w ≠ right g w) :
    (rawSlots (posOr S g) rawSet (slotArg g)).card = 16 := by
  rw [rawSlots_card _ _ _]
  · simp [rawSet]
  · intro r hr
    obtain ⟨i,rfl⟩ := rawSet_mem.mp hr
    rw [← hcount i]
    apply Finset.card_bij (fun s _ => s.1)
    · intro s hs
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hs
      have hm := (Finset.mem_product.mp hs).1
      exact mem_readers.mpr ⟨(mem_lightOR.mp hm).1,slot_read.mp ⟨s.2,by simpa using he⟩⟩
    · rintro ⟨w,b⟩ hw ⟨v,c⟩ hv he
      dsimp at he
      subst v
      obtain ⟨hw,ew⟩ := Finset.mem_filter.mp hw
      obtain ⟨_,ev⟩ := Finset.mem_filter.mp hv
      have hs := (mem_lightOR.mp (Finset.mem_product.mp hw).1).1
      cases b <;> cases c
      · rfl
      · exact False.elim (hne _ hs (ew.trans ev.symm))
      · exact False.elim (hne _ hs (ev.trans ew.symm))
      · rfl
    · intro w hw
      have hm := mem_readers.mp hw
      obtain ⟨b,hb⟩ := slot_read.mpr hm.2
      have hp : support S g (raw i) ≠ ∅ := by simp [support_raw hg]
      have hl := posOr_of_consumer hg hm.1 (hop i w hw) hm.2 hp
      exact ⟨(w,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl,Finset.mem_univ _⟩,hb⟩,rfl⟩

private theorem raw_pair_small {S g w} (hg : Good 10 S g)
    (hw : w ∈ rawPair (posOr S g) rawSet (slotArg g)) :
    (support S g w).card ≤ 2 := by
  obtain ⟨hp,h1,h2⟩ := Finset.mem_filter.mp hw
  obtain ⟨hw,ho,_⟩ := mem_lightOR.mp hp
  rw [support_or hg hw ho]
  have he := Finset.card_union_le (support S g (left g w)) (support S g (right g w))
  change left g w ∈ rawSet at h1
  change right g w ∈ rawSet at h2
  rw [slot_support hg h1,slot_support hg h2] at he
  exact he

theorem concrete_large_count {S g} (hg : Good 10 S g)
    (hcount : ∀ i : Input, (readers S g (raw i)).card = 2)
    (hop : ∀ (i : Input) w, w ∈ readers S g (raw i) → isAnd g w = false)
    (hne : ∀ w ∈ S, left g w ≠ right g w)
    (hnoFixed : ∀ w ∈ S, ∀ r, reads g w r → r ∈ S ∨ ∃ i : Input, raw i = r)
    (hpair : ∀ w ∈ S, isAnd g w = false → ∀ i j : Input, i ≠ j →
      reads g w (raw i) → reads g w (raw j) → ∃ v ∈ readers S g w, isAnd g v = false)
    (handUse : ∀ w ∈ posAnd S g, ∃ v ∈ readers S g w, isAnd g v = false)
    (handSize : ∀ w ∈ S, isAnd g w = true → (support S g w).card ≤ 2) :
    (large S g).card + (posAnd S g).card + 32 ≤ 3 * (posOr S g).card := by
  have hor {w : ℕ} (hw : w ∈ S) (hcard : 3 ≤ (support S g w).card) : w ∈ posOr S g := by
    have ho : isAnd g w = false := by
      cases h : isAnd g w
      · rfl
      · have := handSize w hw h
        omega
    refine mem_lightOR.mpr ⟨hw,ho,?_⟩
    intro h
    rw [h,Finset.card_empty] at hcard
    omega
  apply large_count _ _ _ rawSet (slotArg g) (raw_slot_card hg hcount hop hne)
  · intro w hw
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hw
    exact hor hs (by omega)
  · rw [Finset.disjoint_left]
    intro w h1 h2
    have ht := (Finset.mem_filter.mp h1).2.1
    have hf := (mem_lightOR.mp h2).2.1
    simp_all
  · rw [Finset.disjoint_left]
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact rawSet_disj hg (mem_lightOR.mp (Finset.mem_filter.mp hw).1).1
    · exact rawSet_disj hg (Finset.mem_filter.mp hw).1
  · intro w hw
    have hc : (∃ v ∈ readers S g w, isAnd g v = false) ∧ support S g w ≠ ∅ := by
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨hp,h1,h2⟩ := Finset.mem_filter.mp hw
        obtain ⟨hs,ho,hpos⟩ := mem_lightOR.mp hp
        obtain ⟨i,hi⟩ := rawSet_mem.mp h1
        obtain ⟨j,hj⟩ := rawSet_mem.mp h2
        have hi' : raw i = left g w := hi
        have hj' : raw j = right g w := hj
        have hij : i ≠ j := fun h => hne _ hs (hi'.symm.trans (h ▸ hj'))
        exact ⟨hpair w hs ho i j hij (Or.inl hi'.symm) (Or.inr hj'.symm),hpos⟩
      · exact ⟨handUse w hw,(Finset.mem_filter.mp hw).2.2⟩
    obtain ⟨⟨v,hv,ho⟩,hp⟩ := hc
    obtain ⟨hs,hr⟩ := mem_readers.mp hv
    obtain ⟨b,hb⟩ := slot_read.mpr hr
    exact ⟨(v,b),Finset.mem_product.mpr ⟨posOr_of_consumer hg hs ho hr hp,Finset.mem_univ _⟩,hb⟩
  · intro w hw ⟨b,hb⟩
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hw
    have ho := (mem_lightOR.mp (hor hs (by omega))).2.1
    have he : (support S g (slotArg g (w,b))).card = 1 := slot_support hg hb
    have hn : 3 ≤ (support S g (slotArg g (w,!b))).card := by
      have hu := Finset.card_union_le (support S g (left g w)) (support S g (right g w))
      rw [support_or hg hs ho] at hc
      cases b <;> simp [slotArg] at he ⊢ <;> omega
    have hnraw : slotArg g (w,!b) ∉ rawSet := by
      intro hr
      have := slot_support hg hr
      omega
    have hnpair : slotArg g (w,!b) ∉ rawPair (posOr S g) rawSet (slotArg g) := by
      intro hr
      have := raw_pair_small hg hr
      omega
    have hm : slotArg g (w,!b) ∈ S := by
      have hr := hnoFixed w hs _ (slot_read.mp ⟨!b,rfl⟩)
      exact hr.resolve_right (fun h => hnraw (rawSet_mem.mpr h))
    exact ⟨!b,hor hm hn,hnraw,hnpair⟩

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not.CrownSupport

open Finset

def Separates (A B : Finset (Fin 8)) (i j : Fin 8) : Prop :=
  (i ∈ A \ B ∧ j ∈ B \ A) ∨ (j ∈ A \ B ∧ i ∈ B \ A)

private theorem code_injective {a : ℕ} (L R : Fin a → Finset (Fin 8))
    (cover : ∀ i j, i ≠ j → ∃ k, Separates (L k) (R k) i j)
    (c : Fin 8 → Fin a → Bool)
    (left : ∀ i k, i ∈ L k \ R k → c i k = true)
    (right : ∀ i k, i ∈ R k \ L k → c i k = false) :
    Function.Injective c := by
  intro i j eq
  by_contra ne
  obtain ⟨k, hk | hk⟩ := cover i j ne
  · have h := congrFun eq k
    rw [left i k hk.1, right j k hk.2] at h
    contradiction
  · have h := congrFun eq k
    rw [right i k hk.2, left j k hk.1] at h
    contradiction

private theorem code_and_bound {a : ℕ} (L R : Fin a → Finset (Fin 8))
    (cover : ∀ i j, i ≠ j → ∃ k, Separates (L k) (R k) i j) : 3 ≤ a := by
  let c (i : Fin 8) (k : Fin a) : Bool := decide (i ∈ L k \ R k)
  have cinj : Function.Injective c := code_injective L R cover c
    (fun i k h => decide_eq_true h)
    (fun i k h => decide_eq_false (fun h' => (Finset.mem_sdiff.mp h').2
      (Finset.mem_sdiff.mp h).1))
  have h := Fintype.card_le_of_injective c cinj
  simp at h
  by_contra hn
  interval_cases a <;> norm_num at h

private theorem three_and_facets
    (L R : Fin 3 → Finset (Fin 8))
    (cover : ∀ i j, i ≠ j → ∃ k, Separates (L k) (R k) i j) :
    let F : Fin 3 × Bool → Finset (Fin 8) := fun x => if x.2 then L x.1 else R x.1
    (∀ k, L k ∩ R k = ∅) ∧ Function.Injective F ∧ ∀ x, (F x).card = 4 := by
  classical
  let c (i : Fin 8) (k : Fin 3) : Bool := decide (i ∈ L k \ R k)
  have cinj : Function.Injective c := code_injective L R cover c
    (fun i k h => decide_eq_true h)
    (fun i k h => decide_eq_false (fun h' => (Finset.mem_sdiff.mp h').2
      (Finset.mem_sdiff.mp h).1))
  have csurj : Function.Surjective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨cinj, by decide⟩ |>.2
  have cl (i : Fin 8) (k : Fin 3) (h : i ∈ L k \ R k) : c i k = true :=
    decide_eq_true h
  have cr (i : Fin 8) (k : Fin 3) (h : i ∈ R k \ L k) : c i k = false :=
    decide_eq_false (fun h' => (Finset.mem_sdiff.mp h').2 (Finset.mem_sdiff.mp h).1)
  have complete (i : Fin 8) (k : Fin 3) : i ∈ L k \ R k ∨ i ∈ R k \ L k := by
    by_contra neither
    push Not at neither
    let d := Function.update (c i) k true
    obtain ⟨j,hj⟩ := csurj d
    have ne : j ≠ i := by
      intro eq
      subst j
      have h := congrFun hj k
      rw [show c i k = false from decide_eq_false neither.1] at h
      simp [d] at h
    obtain ⟨l, hl | hl⟩ := cover i j (Ne.symm ne)
    · have hkl : l ≠ k := by
        intro e
        subst l
        exact neither.1 hl.1
      have eq := congrFun hj l
      rw [cr j l hl.2] at eq
      simp [d, Function.update_of_ne hkl, cl i l hl.1] at eq
    · have hkl : l ≠ k := by
        intro e
        subst l
        exact neither.2 hl.2
      have eq := congrFun hj l
      rw [cl j l hl.1] at eq
      simp [d, Function.update_of_ne hkl, cr i l hl.2] at eq
  have left (i : Fin 8) (k : Fin 3) : i ∈ L k ↔ c i k = true := by
    rcases complete i k with h | h
    · simp [cl i k h, (Finset.mem_sdiff.mp h).1]
    · simp [cr i k h, (Finset.mem_sdiff.mp h).2]
  have right (i : Fin 8) (k : Fin 3) : i ∈ R k ↔ c i k = false := by
    rcases complete i k with h | h
    · simp [cl i k h, (Finset.mem_sdiff.mp h).2]
    · simp [cr i k h, (Finset.mem_sdiff.mp h).1]
  let F : Fin 3 × Bool → Finset (Fin 8) := fun x => if x.2 then L x.1 else R x.1
  have memF (i : Fin 8) (x : Fin 3 × Bool) : i ∈ F x ↔ c i x.1 = x.2 := by
    rcases x with ⟨k,b⟩
    cases b <;> simp [F, left, right]
  change (∀ k, L k ∩ R k = ∅) ∧ Function.Injective F ∧ ∀ x, (F x).card = 4
  refine ⟨?_, ?_, ?_⟩
  · intro k
    ext i
    rcases complete i k with h | h <;> simp [Finset.mem_sdiff.mp h]
  · intro ⟨k,b⟩ ⟨l,d⟩ eq
    have hx : (k,b) = (l,d) := by
      by_contra ne
      have witness : ∃ f : Fin 3 → Bool, f k = b ∧ f l ≠ d := by
        by_cases hkl : k = l
        · subst l
          exact ⟨fun _ => b, rfl, fun bd => ne (by simp [bd])⟩
        · exact ⟨Function.update (fun _ => !d) k b, by simp,
            by simp [Function.update_of_ne (Ne.symm hkl)]⟩
      obtain ⟨f,hf,hf'⟩ := witness
      obtain ⟨i,hi⟩ := csurj f
      have m : i ∈ F (k,b) := (memF i (k,b)).mpr (by simpa [hi] using hf)
      have m' := (memF i (l,d)).mp (eq ▸ m)
      exact hf' (by simpa [hi] using m')
    exact hx
  · intro x
    let e : Fin 8 ≃ (Fin 3 → Bool) := Equiv.ofBijective c ⟨cinj, csurj⟩
    have cardFilter : ∀ (k : Fin 3) (b : Bool),
        ((Finset.univ : Finset (Fin 3 → Bool)).filter fun f => f k = b).card = 4 := by decide
    have eqMap : (F x).map e.toEmbedding =
        (Finset.univ : Finset (Fin 3 → Bool)).filter (fun f => f x.1 = x.2) := by
      ext f
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, memF]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact hi
      · intro hf
        obtain ⟨i,rfl⟩ := csurj f
        exact ⟨i,hf,rfl⟩
    simpa using congrArg Finset.card eqMap |>.trans (cardFilter x.1 x.2)

private def Joins {I : Type*} {V : Type*} (p q : I → V) (g : I) (x y : V) : Prop :=
  (p g = x ∧ q g = y) ∨ (p g = y ∧ q g = x)

private instance {I : Type*} {V : Type*} [DecidableEq V] (p q : I → V) (g : I) (x y : V) :
    Decidable (Joins p q g x y) := by unfold Joins; infer_instance

private theorem fin_four_edge_profile :
    ∀ (p q : Fin 3 → Fin 4), (∀ g, p g ≠ q g) →
    (∀ g h, Joins p q g (p h) (q h) → g = h) →
    (∃ e, ∀ g, p g = p e ∨ p g = q e ∨ q g = p e ∨ q g = q e) ∨
    (∃ x y z, (∃ g, Joins p q g x y) ∧ (∃ g, Joins p q g y z) ∧
      (∃ g, Joins p q g z x)) := by
  decide +kernel

private theorem triangle_impossible (X Y Z : Finset (Fin 8))
    (hX : 3 ≤ (X \ Y).card) (hY : 3 ≤ (Y \ Z).card) (hZ : 3 ≤ (Z \ X).card) :
    False := by
  have dXY : Disjoint (X \ Y) (Y \ Z) := by rw [Finset.disjoint_left]; aesop
  have dZ : Disjoint ((X \ Y) ∪ (Y \ Z)) (Z \ X) := by rw [Finset.disjoint_left]; aesop
  have h := Finset.card_le_univ (((X \ Y) ∪ (Y \ Z)) ∪ (Z \ X))
  rw [Finset.card_union_of_disjoint dZ, Finset.card_union_of_disjoint dXY] at h
  simp at h
  omega

private theorem one_cut_small (A B S : Finset (Fin 8))
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Separates A B i j) : S.card ≤ 2 := by
  let c (i : S) : Bool := decide ((i : Fin 8) ∈ A)
  have ci : Function.Injective c := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    rcases h i i.property j j.property ne with h' | h'
    · simp [c, (Finset.mem_sdiff.mp h'.1).1, (Finset.mem_sdiff.mp h'.2).2] at eq
    · simp [c, (Finset.mem_sdiff.mp h'.1).1, (Finset.mem_sdiff.mp h'.2).2] at eq
  simpa using Fintype.card_le_of_injective c ci

private theorem no_separation_of_same_bit {A B : Finset (Fin 8)} {i j : Fin 8}
    (sep : Separates A B i j) : ¬(i ∈ A ↔ j ∈ A) ∧ ¬(i ∈ B ↔ j ∈ B) := by
  rcases sep with h | h <;>
    simp [Finset.mem_sdiff.mp h.1, Finset.mem_sdiff.mp h.2]

private theorem positive_support_large {A B : Finset (Fin 8)}
    (hA : 3 ≤ (A \ B).card) (hB : 3 ≤ (B \ A).card) (h : A ∩ B ≠ ∅) :
    4 ≤ A.card ∧ 4 ≤ B.card := by
  have hi : 0 < (A ∩ B).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hb
  omega

theorem impossible_normalized_profile {W : Type*} [DecidableEq W]
    (a : ℕ) (p q : Fin a → W) (s : W → Finset (Fin 8)) (large : Finset W)
    (hlarge : ∀ w, 4 ≤ (s w).card → w ∈ large)
    (hpair : ∀ g h, ({p g, q g} : Finset W) = {p h, q h} → g = h)
    (hleft : ∀ g, 3 ≤ (s (p g) \ s (q g)).card)
    (hright : ∀ g, 3 ≤ (s (q g) \ s (p g)).card)
    (cover : ∀ i j, i ≠ j → ∃ g, Separates (s (p g)) (s (q g)) i j)
    (z : ℕ)
    (hz : (Finset.univ.filter fun g => s (p g) ∩ s (q g) = ∅).card = z)
    (hzpos : 1 ≤ z)
    (hslots : large.card + 32 + (a-z) ≤ 3*(18-a-z)) : False := by
  classical
  let positive : Finset (Fin a) := Finset.univ.filter fun g => s (p g) ∩ s (q g) ≠ ∅
  have hp : z + positive.card = a := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin a))) (fun g => s (p g) ∩ s (q g) = ∅)
    simpa [hz, positive] using h
  have minA := code_and_bound (s ∘ p) (s ∘ q) cover
  have pne (g : Fin a) : p g ≠ q g := by
    intro heq
    simpa [heq] using hleft g
  have pmem (g : positive) : p g ∈ large ∧ q g ∈ large := by
    have hn : s (p g) ∩ s (q g) ≠ ∅ := (Finset.mem_filter.mp g.property).2
    obtain ⟨hl,hr⟩ := positive_support_large (hleft g) (hright g) hn
    exact ⟨hlarge _ hl, hlarge _ hr⟩
  have join_pair {g h : Fin a} (hj : Joins p q g (p h) (q h)) : g = h := by
    apply hpair
    rcases hj with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2]
    · rw [h1,h2, Finset.pair_comm]
  by_cases a3 : a = 3
  · subst a
    obtain ⟨empty, injF, fac⟩ := three_and_facets (s ∘ p) (s ∘ q) cover
    have allzero : positive = ∅ := by
      ext g
      have he : s (p g) ∩ s (q g) = ∅ := empty g
      simp [positive, he]
    have le : 6 ≤ large.card := by
      let G (x : Fin 3 × Bool) := if x.2 then p x.1 else q x.1
      have eqG (x : Fin 3 × Bool) :
          s (G x) = (if x.2 then (s ∘ p) x.1 else (s ∘ q) x.1) := by
        cases x with
        | mk k b => cases b <;> rfl
      have Gi : Function.Injective G := by
        intro x y eq
        apply injF
        exact (eqG x).symm.trans ((congrArg s eq).trans (eqG y))
      let embed (x : Fin 3 × Bool) : large :=
        ⟨G x, hlarge _ (by rw [eqG x, fac x])⟩
      have ei : Function.Injective embed := fun _ _ h => Gi (congrArg Subtype.val h)
      simpa using Fintype.card_le_of_injective embed ei
    simp [allzero] at hp
    omega
  have a4 : 4 ≤ a := by omega
  have small : a + z ≤ 7 := by omega
  by_cases sum7 : a + z = 7
  · have pp : 1 ≤ positive.card := by omega
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (by omega : 0 < positive.card)
    have ss : ({p g, q g} : Finset W) ⊆ large := by
      have hm := pmem ⟨g,hg⟩
      simp [Finset.insert_subset_iff, hm]
    have h := Finset.card_le_card ss
    simp [Finset.card_pair (pne g)] at h
    omega
  have small : a + z ≤ 6 := by omega
  by_cases sum6 : a + z = 6
  · have pp : 2 ≤ positive.card := by omega
    have two : large.card ≤ 2 := by omega
    obtain ⟨g,hg,h,hh,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < positive.card)
    have sub (j : positive) : ({p j,q j} : Finset W) ⊆ large := by
      have hm := pmem j
      simp [Finset.insert_subset_iff, hm]
    have full (j : positive) : ({p j,q j} : Finset W) = large := by
      apply Finset.eq_of_subset_of_card_le (sub j)
      simpa [Finset.card_pair (pne j)] using two
    exact ne (hpair g h ((full ⟨g,hg⟩).trans (full ⟨h,hh⟩).symm))
  have az : a = 4 ∧ z = 1 := by omega
  have pos3 : positive.card = 3 := by omega
  have large4 : large.card ≤ 4 := by omega
  let e : Fin 3 ≃ positive :=
    (Fintype.equivFinOfCardEq (by simpa using pos3)).symm
  let emb : large ↪ Fin 4 :=
    (Fintype.equivFin large).toEmbedding.trans
      (Fin.castLEEmb (by simpa using large4))
  let P (g : Fin 3) := emb ⟨p (e g), (pmem (e g)).1⟩
  let Q (g : Fin 3) := emb ⟨q (e g), (pmem (e g)).2⟩
  have transfer {g h : Fin 3} (eq : P g = P h) : p (e g) = p (e h) :=
    congrArg Subtype.val (emb.injective eq)
  have transfer' {g h : Fin 3} (eq : P g = Q h) : p (e g) = q (e h) :=
    congrArg Subtype.val (emb.injective eq)
  have transfer'' {g h : Fin 3} (eq : Q g = Q h) : q (e g) = q (e h) :=
    congrArg Subtype.val (emb.injective eq)
  rcases fin_four_edge_profile P Q
      (fun g h => pne (e g) (transfer' h))
      (fun g h heq => e.injective (Subtype.ext (join_pair (by
        rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Or.inl ⟨transfer h1, transfer'' h2⟩
        · exact Or.inr ⟨transfer' h1, (transfer' h2.symm).symm⟩)))) with
      ⟨pivot,touches⟩ | ⟨x,y,z',⟨g,hg⟩,⟨h,hh⟩,⟨i,hi⟩⟩
  · let S := s (p (e pivot)) \ s (q (e pivot))
    have hS : 3 ≤ S.card := hleft (e pivot)
    let zeros : Finset (Fin a) := Finset.univ.filter fun g => s (p g) ∩ s (q g) = ∅
    have cz : zeros.card = 1 := hz.trans az.2
    obtain ⟨only,ho⟩ := Finset.card_eq_one.mp cz
    have hsingle : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Separates (s (p only)) (s (q only)) i j := by
      intro i hI j hJ ne
      obtain ⟨g,hg⟩ := cover i j ne
      have gzero : g ∈ zeros := by
        by_contra ng
        have gp : g ∈ positive := by simpa [zeros, positive] using ng
        let k := e.symm ⟨g,gp⟩
        have ek : (e k : Fin a) = g := congrArg Subtype.val (e.apply_symm_apply ⟨g,gp⟩)
        rw [← ek] at hg
        have lbit : i ∈ s (p (e pivot)) ↔ j ∈ s (p (e pivot)) :=
          iff_of_true (Finset.mem_sdiff.mp hI).1 (Finset.mem_sdiff.mp hJ).1
        have rbit : i ∈ s (q (e pivot)) ↔ j ∈ s (q (e pivot)) :=
          iff_of_false (Finset.mem_sdiff.mp hI).2 (Finset.mem_sdiff.mp hJ).2
        obtain t | t | t | t := touches k
        · apply (no_separation_of_same_bit hg).1
          rwa [transfer t]
        · apply (no_separation_of_same_bit hg).1
          rwa [transfer' t]
        · apply (no_separation_of_same_bit hg).2
          rwa [← transfer' t.symm]
        · apply (no_separation_of_same_bit hg).2
          rwa [transfer'' t]
      have eq : g = only := by simpa [ho] using gzero
      simpa [eq] using hg
    have hm := one_cut_small _ _ S hsingle
    omega
  · have : Nonempty large := ⟨⟨p (e 0), (pmem (e 0)).1⟩⟩
    let get (u : Fin 4) := Function.invFun emb u
    have getP (g : Fin 3) : (get (P g) : W) = p (e g) :=
      congrArg Subtype.val (Function.leftInverse_invFun emb.injective _)
    have getQ (g : Fin 3) : (get (Q g) : W) = q (e g) :=
      congrArg Subtype.val (Function.leftInverse_invFun emb.injective _)
    have diff (g : Fin 3) {u v : Fin 4} (hj : Joins P Q g u v) :
        3 ≤ (s (get u) \ s (get v)).card := by
      rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa [getP, getQ] using hleft (e g)
      · simpa [getP, getQ] using hright (e g)
    exact triangle_impossible _ _ _ (diff g hg) (diff h hh) (diff i hi)

end PEqualNP.Outside.L_meta_18830_not.CrownSupport

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

abbrev dark (S : Finset ℕ) (g : Gates) (w : ℕ) : Prop := support S g w = ∅

def allAnd (S : Finset ℕ) (g : Gates) : Finset ℕ := S.filter fun w => isAnd g w = true

def positiveAnd (S : Finset ℕ) (g : Gates) : Finset ℕ :=
  S.filter fun w => isAnd g w = true ∧ support S g w ≠ ∅

def wide (S : Finset ℕ) (g : Gates) : Finset ℕ := S.filter fun w => 4 ≤ (support S g w).card

theorem dark_reader {S g o} (hg : Good 10 S g) (hs : solves S g o Finset.univ)
    (hmin : minimal S) (hmix : noMixed S g)
    (w : ℕ) (hw : w ∈ S) (hd : dark S g w) (hwo : w ≠ o) :
    ∃ t ∈ darkOR S g (dark S g), crReads g t w := by
  obtain ⟨t, ht, htread⟩ := forbids_dead_gate hg hs hmin w hw hwo
  have hor : isAnd g t = false := by
    cases ha : isAnd g t
    · rfl
    · obtain ⟨hl, hr⟩ := and_operands_lit hg hs hmin ht ha
      rcases htread with h | h
      · exact (hl (h ▸ hd)).elim
      · exact (hr (h ▸ hd)).elim
  have hBoth : dark S g (left g t) ∧ dark S g (right g t) := by
    have hmo := hmix t ht hor
    rcases htread with h | h
    · exact ⟨h ▸ hd, hmo.mp (h ▸ hd)⟩
    · exact ⟨hmo.mpr (h ▸ hd), h ▸ hd⟩
  have hdt : dark S g t := by
    unfold dark at *
    rw [support_or hg ht hor, hBoth.1, hBoth.2]
    simp
  exact ⟨t, mem_darkOR.mpr ⟨ht, hdt, hor⟩, htread⟩

theorem darkAnd_pos {S g o} (hg : Good 10 S g) (hs : solves S g o Finset.univ)
    (hmin : minimal S) : 0 < (darkAND S g (dark S g)).card := by
  apply darkAND_pos hg (output_gate hg hs) (solves_dark hs)
  intro w hw
  obtain ⟨hw, hd, hor⟩ := mem_darkOR.mp hw
  have he := support_or hg hw hor
  rw [show support S g w = ∅ from hd] at he
  have hl : dark S g (left g w) := (Finset.union_eq_empty.mp he.symm).1
  have hgate : left g w ∈ S := by
    rcases operand_nofixed hg hs hmin w hw _ (Or.inl rfl) with h | ⟨i, hi⟩
    · exact h
    · change support S g (left g w) = ∅ at hl
      rw [← hi, support_raw hg] at hl
      simp at hl
  exact ⟨hgate, hl⟩

theorem and_support_le_two {S g w} (hg : Good 10 S g) (hw : w ∈ S)
    (hA : isAnd g w = true)
    (hl : 3 ≤ (support S g (left g w) \ support S g (right g w)).card)
    (hr : 3 ≤ (support S g (right g w) \ support S g (left g w)).card) :
    (support S g w).card ≤ 2 := by
  let A := support S g (left g w)
  let B := support S g (right g w)
  have hu : (A ∪ B).card ≤ 8 := Finset.card_le_univ _
  have h1 := Finset.card_sdiff_add_card A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  rw [support_and hg hw hA]
  change (A ∩ B).card ≤ 2
  change 3 ≤ (A \ B).card at hl
  change 3 ≤ (B \ A).card at hr
  omega

theorem and_operand_at_least_three {S g w} (side : Bool)
    (hl : 3 ≤ (support S g (left g w) \ support S g (right g w)).card)
    (hr : 3 ≤ (support S g (right g w) \ support S g (left g w)).card) :
    3 ≤ (support S g (if side then right g w else left g w)).card := by
  cases side
  · exact hl.trans (Finset.card_le_card Finset.sdiff_subset)
  · exact hr.trans (Finset.card_le_card Finset.sdiff_subset)

theorem seed_pair_pos {i j : Input} {w : ℕ} (h : seed {i,j} w = true) :
    seed {i} w = true ∨ seed {j} w = true := by
  simp only [seed, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with h | ⟨k, (h | h), he⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨k, h, he⟩)
  · exact Or.inr (Or.inr ⟨k, h, he⟩)

theorem normalized_profile_contradiction {S g o} (hg : Good 10 S g)
    (hs : solves S g o Finset.univ) (hmin : minimal S) (hmix : noMixed S g)
    (hsize : S.card ≤ 17)
    (harg : ∀ w ∈ allAnd S g,
      left g w ∈ S ∧ right g w ∈ S ∧
      3 ≤ (support S g (left g w) \ support S g (right g w)).card ∧
      3 ≤ (support S g (right g w) \ support S g (left g w)).card)
    (hslots : (wide S g).card + (positiveAnd S g).card + 32 ≤
      3 * (lightOR S g (dark S g)).card) : False := by
  classical
  let A := allAnd S g
  let a := A.card
  let D := darkAND S g (dark S g)
  let z := D.card
  let e : Fin a ≃ ↥A := (Finset.equivFin A).symm
  let p (k : Fin a) := left g (e k).val
  let q (k : Fin a) := right g (e k).val
  let s (w : ℕ) := if w ∈ S then support S g w else ∅
  have hop (k : Fin a) : (e k).val ∈ S ∧ isAnd g (e k).val = true :=
    Finset.mem_filter.mp (e k).property
  have hp (k : Fin a) : s (p k) = support S g (left g (e k).val) :=
    ite_eq_left (harg _ (e k).property).1
  have hq (k : Fin a) : s (q k) = support S g (right g (e k).val) :=
    ite_eq_left (harg _ (e k).property).2.1
  have hcard : z + (positiveAnd S g).card = a := by
    have hh := Finset.card_filter_add_card_filter_not (s := A) (dark S g)
    have h1 : A.filter (dark S g) = D := by
      ext w
      simp [A, D, allAnd, mem_darkAND, and_assoc, and_left_comm, and_comm]
    have h2 : A.filter (fun w => ¬ dark S g w) = positiveAnd S g := by
      ext w
      simp [A, allAnd, positiveAnd, and_assoc]
    rwa [h1, h2] at hh
  have hbudget := lightOR_budget (dark_reader hg hs hmin hmix)
  change a + (lightOR S g (dark S g)).card + z ≤ S.card + 1 at hbudget
  have hbound : (wide S g).card + 32 + (a-z) ≤ 3 * (18-a-z) := by omega
  refine PEqualNP.Outside.L_meta_18830_not.CrownSupport.impossible_normalized_profile a p q s (wide S g) ?_ ?_ ?_ ?_ ?_ z ?_
    (darkAnd_pos hg hs hmin) hbound
  · intro w hw
    by_cases h : w ∈ S
    · exact Finset.mem_filter.mpr ⟨h, by simpa [s,h] using hw⟩
    · simp [s,h] at hw
  · intro i j heq
    have he := no_duplicate_gate hg hs hmin (hop i).1 (hop j).1
      ((hop i).2.trans (hop j).2.symm) heq
    exact e.injective (Subtype.ext he)
  · intro i
    rw [hp i, hq i]
    exact (harg _ (e i).property).2.2.1
  · intro i
    rw [hp i, hq i]
    exact (harg _ (e i).property).2.2.2
  · intro i j hij
    obtain ⟨w, hw, hwAnd, hcut⟩ := separating_and hg
      (fun _ _ => seed_pair_pos) (hs.1 i (Finset.mem_univ _)) (hs.1 j (Finset.mem_univ _))
      (hs.2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
    have hwA : w ∈ A := Finset.mem_filter.mpr ⟨hw, hwAnd⟩
    let k := e.symm ⟨w, hwA⟩
    have hk : (e k).val = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwA⟩)
    refine ⟨k, ?_⟩
    rw [hp k, hq k, hk]
    simp only [PEqualNP.Outside.L_meta_18830_not.CrownSupport.Separates, Finset.mem_sdiff, mem_support]
    rcases hcut with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · exact Or.inl ⟨⟨h1, fun h => Bool.noConfusion (h.symm.trans h4)⟩,
        ⟨h3, fun h => Bool.noConfusion (h.symm.trans h2)⟩⟩
    · exact Or.inr ⟨⟨h1, fun h => Bool.noConfusion (h.symm.trans h4)⟩,
        ⟨h3, fun h => Bool.noConfusion (h.symm.trans h2)⟩⟩
  · change (Finset.univ.filter fun k : Fin a => s (p k) ∩ s (q k) = ∅).card = D.card
    refine Finset.card_bij' (fun k _ => (e k).val) (fun w hw => e.symm ⟨w, ?_⟩) ?_ ?_ ?_ ?_
    · obtain ⟨hw, _, hwA⟩ := mem_darkAND.mp hw
      exact Finset.mem_filter.mpr ⟨hw, hwA⟩
    · intro k hk
      refine mem_darkAND.mpr ⟨(hop k).1, ?_, (hop k).2⟩
      have he := (Finset.mem_filter.mp hk).2
      rw [hp k, hq k, ← support_and hg (hop k).1 (hop k).2] at he
      exact he
    · intro w hw
      obtain ⟨hwS, hwd, hwAnd⟩ := mem_darkAND.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hp, hq]
      rw [e.apply_symm_apply, ← support_and hg hwS hwAnd]
      exact hwd
    · intro k hk
      exact e.symm_apply_apply k
    · intro w hw
      exact congrArg Subtype.val (e.apply_symm_apply _)

end PEqualNP.Outside.L_meta_18830_not

namespace PEqualNP.Outside.L_meta_18830_not

open PEqualNP.Outside.L_meta_18830_not.LibraryCrown

private theorem exists_minimum {S g o} (hg : Good 10 S g)
    (hs : solves S g o Finset.univ) :
    ∃ T f v, Good 10 T f ∧ solves T f v Finset.univ ∧ T.card ≤ S.card ∧ minimal T := by
  classical
  let ok (k : ℕ) := ∃ T f v, Good 10 T f ∧ solves T f v Finset.univ ∧ T.card = k
  have hex : ∃ k, ok k := ⟨S.card, S, g, o, hg, hs, rfl⟩
  obtain ⟨T,f,v,hg',hs',he⟩ := Nat.find_spec hex
  refine ⟨T,f,v,hg',hs',he ▸ ?_, ?_⟩
  · exact Nat.find_min' hex ⟨S,g,o,hg,hs,rfl⟩
  · intro U h w hU hw
    rw [he]
    exact Nat.find_min' hex ⟨U,h,w,hU,hw,rfl⟩

private theorem six_bound (i j : Input) (hij : i ≠ j) :
    readerBound (((Finset.univ : Finset Input).erase i).erase j) 13 := by
  intro S g o hg hs
  apply solves_six_bound hg hs
  have hj : j ∈ (Finset.univ : Finset Input).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
  decide

private theorem seven_bound (i : Input) : readerBound ((Finset.univ : Finset Input).erase i) 15 := by
  intro S g o hg hs
  apply solves_seven_bound_independent hg hs
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  decide

private theorem threshold_eight_contradiction {S g o} (hg₀ : Good 10 S g)
    (hs₀ : solves S g o Finset.univ) (hz₀ : S.card ≤ 17) : False := by
  obtain ⟨T,f,v,hg,hs,hsize,hmin⟩ := exists_minimum hg₀ hs₀
  obtain ⟨U,c,out,hgood,hsol,hU,hmix⟩ := hoist_mixed hg hs
  have hbudget : U.card ≤ 17 := hU.trans (hsize.trans hz₀)
  have hminimal : minimal U := fun V d w hd hw => hU.trans (hmin V d w hd hw)
  have hclean := operand_nofixed hgood hsol hminimal
  have hraw (i : Input) := raw_readers_exactly_two hgood hsol hminimal hclean hmix
    (seven_bound i) hbudget
  have hrawOR : ∀ (i : Input) w, w ∈ readers U c (raw i) → isAnd c w = false :=
    fun i => (hraw i).2
  have hPair (w : ℕ) (hw : w ∈ U) (hop : isAnd c w = false) (i j : Input) (hij : i ≠ j)
      (hi : reads c w (raw i)) (hj : reads c w (raw j)) :
      ∃ z ∈ readers U c w, isAnd c z = false ∧ ∀ z' ∈ readers U c w, z' = z :=
    raw_pair_unique_or_reader (k := 13) hgood hsol hminimal (by decide) (Finset.mem_univ i)
      hij hw hop hi hj (hraw i).1 (hraw j).1 (hrawOR j) (seven_bound i) (six_bound i j hij) hbudget
  have halias (i j : Input) (hij : i ≠ j) :
      ∃ D : Finset ℕ, D ⊆ U ∧ D.card = 4 ∧
        ∀ w ∈ D, isAnd c w = false ∧
          ∃ r < w, ∀ A : Finset Input, i ∉ A → j ∉ A → run U c A w = run U c A r := by
    apply four_or_aliases hgood hij (hraw i).1 (hraw j).1
    · intro w hw
      exact (Finset.mem_union.mp hw).elim (hrawOR i w) (hrawOR j w)
    · intro u hu v hv huo hvo hs
      apply no_duplicate_gate hgood hsol hminimal hu hv (huo.trans hvo.symm)
      rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · rw [h1,h2]
      · rw [h1,h2]
        exact Finset.pair_comm _ _
    · intro q hqi hqj
      obtain ⟨z,hz,ho,_⟩ := hPair q (mem_readers.mp hqi).1 (hrawOR i q hqi) i j hij
        (mem_readers.mp hqi).2 (mem_readers.mp hqj).2
      exact ⟨z,hz,ho⟩
    · intro q hqi hqj w hw hw'
      have horq := hrawOR i q hqi
      obtain ⟨z,hz,hzo,hunique⟩ := hPair q (mem_readers.mp hqi).1 horq i j hij
        (mem_readers.mp hqi).2 (mem_readers.mp hqj).2
      have hwor := hunique w hw ▸ hzo
      rcases Finset.mem_union.mp hw' with h | h
      · exact no_or_absorption hgood hsol hminimal (mem_readers.mp hqi).1 (mem_readers.mp hw).1
          horq hwor (mem_readers.mp hqi).2 (mem_readers.mp hw).2 (mem_readers.mp h).2
      · exact no_or_absorption hgood hsol hminimal (mem_readers.mp hqj).1 (mem_readers.mp hw).1
          horq hwor (mem_readers.mp hqj).2 (mem_readers.mp hw).2 (mem_readers.mp h).2
  have hdiff (w : ℕ) (hw : w ∈ U) (ha : isAnd c w = true) :
      3 ≤ (support U c (left c w) \ support U c (right c w)).card ∧
      3 ≤ (support U c (right c w) \ support U c (left c w)).card :=
    ⟨and_support_difference hgood hsol hbudget halias hw ha (Or.inl ⟨rfl,rfl⟩),
      and_support_difference hgood hsol hbudget halias hw ha (Or.inr ⟨rfl,rfl⟩)⟩
  have handSize (w : ℕ) (hw : w ∈ U) (ha : isAnd c w = true) :=
    and_support_le_two hgood hw ha (hdiff w hw ha).1 (hdiff w hw ha).2
  have hAG (w : ℕ) (hw : w ∈ U) (ha : isAnd c w = true) (r : ℕ) (hr : reads c w r) : r ∈ U := by
    rcases hclean w hw r hr with h | ⟨i, hi⟩
    · exact h
    · subst r
      have hf := hrawOR i w (mem_readers.mpr ⟨hw,hr⟩)
      simp [ha] at hf
  have handUse (w : ℕ) (hw : w ∈ posAnd U c) :
      ∃ v ∈ readers U c w, isAnd c v = false := by
    obtain ⟨hwU, hwA, hpos⟩ := Finset.mem_filter.mp hw
    have hwo : w ≠ out := fun he => hpos (he ▸ solves_dark hsol)
    obtain ⟨v,hv,hvr⟩ := forbids_dead_gate hgood hsol hminimal w hwU hwo
    refine ⟨v,mem_readers.mpr ⟨hv,hvr⟩,?_⟩
    cases hA : isAnd c v
    · rfl
    · have hle := handSize w hwU hwA
      have hd := hdiff v hv hA
      rcases hvr with e | e
      · have h3 := and_operand_at_least_three false hd.1 hd.2
        change 3 ≤ (support U c (left c v)).card at h3
        rw [e] at h3
        omega
      · have h3 := and_operand_at_least_three true hd.1 hd.2
        change 3 ≤ (support U c (right c v)).card at h3
        rw [e] at h3
        omega
  apply normalized_profile_contradiction hgood hsol hminimal hmix hbudget
  · intro w hw
    obtain ⟨hw, ha⟩ := Finset.mem_filter.mp hw
    exact ⟨hAG w hw ha _ (Or.inl rfl), hAG w hw ha _ (Or.inr rfl), hdiff w hw ha⟩
  · exact concrete_large_count hgood (fun i => (hraw i).1) hrawOR
      (fun _ => operands_distinct hgood hsol hminimal) hclean
      (fun w hw ho i j hij hi hj => by
        obtain ⟨v,hv,hvo,_⟩ := hPair w hw ho i j hij hi hj
        exact ⟨v,hv,hvo⟩)
      handUse handSize

end PEqualNP.Outside.L_meta_18830_not

theorem PEqualNP.Outside.L_meta_18830_not :
    ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => decide (u ≠ v)) 25) := by
  intro h
  obtain ⟨S,g,o,hg,hsize,hs⟩ := PEqualNP.Outside.L_meta_18830_not.from_rep h
  exact PEqualNP.Outside.L_meta_18830_not.threshold_eight_contradiction hg hs hsize
