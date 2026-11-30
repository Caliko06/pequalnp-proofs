import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88231

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

theorem knownCloses_of_mem {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)} {b : Nat × List Nat × Nat × Nat}
    (hmem : b ∈ bounds) (hb : boundCloses target state b = true) :
    knownCloses target bounds state = true := by
  induction bounds with
  | nil => cases hmem
  | cons x xs ih =>
    change (boundCloses target state x || knownCloses target xs state) = true
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hb]; rfl
    · rw [ih htl]; cases boundCloses target state x <;> rfl

theorem treeBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (hf : treeBlock lo hi f = true)
    (himp : ∀ i, lo ≤ i → i < hi → f i = true → g i = true) :
    treeBlock lo hi g = true := by
  unfold treeBlock at hf ⊢
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      (∀ i, a ≤ i → i < b → f i = true → g i = true) →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then g x else next x m && next m y
          else true) steps) a b = true from
    this (hi - lo + 1) lo hi hf himp
  intro steps
  induction steps with
  | zero => intro a b _ _; rfl
  | succ s ih =>
    intro a b h hfg
    dsimp only at h ⊢
    cases hlt : Nat.blt a b
    · rfl
    · simp only [hlt, ite_true] at h ⊢
      have hab : a < b := Nat.blt_eq.mp hlt
      cases heq : Nat.beq a ((a + b) / 2)
      · simp only [heq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
        exact ⟨ih a ((a + b) / 2) h.1 (fun i h1 h2 => hfg i h1 (by omega)),
               ih ((a + b) / 2) b h.2 (fun i h1 h2 => hfg i (by omega) h2)⟩
      · simp only [heq, ite_true] at h ⊢
        exact hfg a (Nat.le_refl a) hab h

def nthBound (bounds : List (Nat × List Nat × Nat × Nat)) (i : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  (List.rec (motive := fun _ => Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ => none)
    (fun b _ ih k => Nat.rec (some b) (fun m _ => ih m) k) bounds) i

theorem nthBound_mem {bounds : List (Nat × List Nat × Nat × Nat)} {i : Nat} {b : Nat × List Nat × Nat × Nat}
    (h : nthBound bounds i = some b) : b ∈ bounds := by
  induction bounds generalizing i with
  | nil => simp [nthBound] at h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem _ (ih h)

def knownClosesTopF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match bounds with
  | [] => false
  | b0 :: rest =>
    Bool.rec
      (match rest with
       | [] => false
       | b1 :: rest1 =>
         Bool.rec
           (match rest1 with
            | [] => false
            | b2 :: _ => boundClosesF state b2)
           true (boundClosesF state b1))
      true (boundClosesF state b0)

theorem knownClosesTopF_imp {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : knownClosesTopF bounds state = true) :
    knownCloses target bounds state = true := by
  cases bounds with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    unfold knownClosesTopF at h; dsimp only at h
    have h0 := hgoals b0 List.mem_cons_self
    cases hb0 : boundClosesF state b0
    · rw [hb0] at h; dsimp only at h
      cases rest with
      | nil => exact Bool.noConfusion h
      | cons b1 rest1 =>
        dsimp only at h
        have h1 := hgoals b1 (List.mem_cons_of_mem _ List.mem_cons_self)
        cases hb1 : boundClosesF state b1
        · rw [hb1] at h; dsimp only at h
          cases rest1 with
          | nil => exact Bool.noConfusion h
          | cons b2 rest2 =>
            dsimp only at h
            have h2 := hgoals b2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [boundClosesF_eq h2.1 h2.2] at h
            exact knownCloses_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
        · rw [boundClosesF_eq h1.1 h1.2] at hb1
          exact knownCloses_of_mem (List.mem_cons_of_mem _ List.mem_cons_self) hb1
    · rw [boundClosesF_eq h0.1 h0.2] at hb0
      exact knownCloses_of_mem List.mem_cons_self hb0

def edgeAxis (mask goal stride lm : Nat) : Nat :=
  let neg := Nat.xor mask goal
  Nat.land (Nat.lor (Nat.land (Nat.shiftRight goal stride) neg)
    (Nat.land goal (Nat.shiftRight neg stride))) lm

def edgePack (mask goal : Nat) : Nat :=
  Nat.lor (edgeAxis mask goal 1 0x5555555555555555)
    (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 2 0x3333333333333333) 64)
      (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f) 128)
        (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 8 0x00ff00ff00ff00ff) 192)
          (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 16 0x0000ffff0000ffff) 256)
            (Nat.shiftLeft (edgeAxis mask goal 32 0x00000000ffffffff) 320)))))

def sepAxis (stride lm w : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.shiftRight w stride) w) lm

def sepPack (w : Nat) : Nat :=
  Nat.lor (sepAxis 1 0x5555555555555555 w)
    (Nat.lor (Nat.shiftLeft (sepAxis 2 0x3333333333333333 w) 64)
      (Nat.lor (Nat.shiftLeft (sepAxis 4 0x0f0f0f0f0f0f0f0f w) 128)
        (Nat.lor (Nat.shiftLeft (sepAxis 8 0x00ff00ff00ff00ff w) 192)
          (Nat.lor (Nat.shiftLeft (sepAxis 16 0x0000ffff0000ffff w) 256)
            (Nat.shiftLeft (sepAxis 32 0x00000000ffffffff w) 320)))))

def orSep (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ ih => Nat.lor (sepPack w) ih) ws

theorem edgeAxis_live {mask goal stride lm k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset)
    {n : Nat} (he : (edgeAxis mask goal stride lm).testBit n = true) :
    ∃ w ∈ ws, (sepAxis stride lm w).testBit n = true := by
  unfold edgeAxis at he
  change (((goal >>> stride &&& (mask ^^^ goal)) ||| (goal &&& ((mask ^^^ goal) >>> stride))) &&& lm).testBit n = true at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨hcases, hlm⟩ := he
  have hpm : ∀ j, goal.testBit j = true → mask.testBit j = true := fun j hg => by
    have e := congrArg (fun x => x.testBit j) hgm
    simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
  have hnm : ∀ j, (mask ^^^ goal).testBit j = true → mask.testBit j = true ∧ goal.testBit j = false := fun j hn => by
    rw [Nat.testBit_xor] at hn
    cases hm : mask.testBit j <;> cases hg : goal.testBit j <;> simp_all
  have hsep : ∃ w ∈ ws, w.testBit (stride + n) ≠ w.testBit n := by
    by_contra! hall
    rcases hcases with ⟨hg1, hn0⟩ | ⟨hg0, hn1⟩
    · have h1 := hpm (stride + n) hg1
      have h0 := hnm n hn0
      have eq := liveBin_agrees h1 h0.1 hlive (fun w hw => hall w (List.mem_toFinset.mp hw))
      rw [hg1, h0.2] at eq; exact Bool.noConfusion eq
    · have h0 := hpm n hg0
      have h1 := hnm (stride + n) hn1
      have eq := liveBin_agrees h0 h1.1 hlive (fun w hw => (hall w (List.mem_toFinset.mp hw)).symm)
      rw [hg0, h1.2] at eq; exact Bool.noConfusion eq
  obtain ⟨w, hw, hne⟩ := hsep
  refine ⟨w, hw, ?_⟩
  unfold sepAxis
  change (((w >>> stride) ^^^ w) &&& lm).testBit n = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hlm, Bool.and_true]
  cases hb1 : w.testBit (stride + n) <;> cases hb2 : w.testBit n <;> simp_all

theorem orSep_testBit {ws : List Nat} {w j : Nat}
    (hw : w ∈ ws) (hb : (sepPack w).testBit j = true) : (orSep ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    change (sepPack x ||| orSep xs).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

theorem sepPack_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    Nat.beq (Nat.land (edgePack mask goal) (orSep ws)) (edgePack mask goal) = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  change ((edgePack mask goal) &&& (orSep ws)).testBit j = (edgePack mask goal).testBit j
  rw [Nat.testBit_and]
  cases he : (edgePack mask goal).testBit j
  · rfl
  · simp only [Bool.true_and]
    have hlane (stride lm shift : Nat)
        (hl : (edgeAxis mask goal stride lm <<< shift).testBit j = true)
        (hs : ∀ w, (sepAxis stride lm w <<< shift).testBit j = true → (sepPack w).testBit j = true) :
        (orSep ws).testBit j = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive hl.2
      apply orSep_testBit hw
      apply hs w
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl.1, hsw⟩
    unfold edgePack at he
    change (edgeAxis mask goal 1 0x5555555555555555 |||
      ((edgeAxis mask goal 2 0x3333333333333333 <<< 64) |||
        ((edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f <<< 128) |||
          ((edgeAxis mask goal 8 0x00ff00ff00ff00ff <<< 192) |||
            ((edgeAxis mask goal 16 0x0000ffff0000ffff <<< 256) |||
              (edgeAxis mask goal 32 0x00000000ffffffff <<< 320)))))).testBit j = true at he
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive h0
      exact orSep_testBit hw (by
        unfold sepPack
        change (sepAxis 1 0x5555555555555555 w ||| _).testBit j = true
        simp [Nat.testBit_or, hsw])
    · exact hlane 2 0x3333333333333333 64 h1 (fun w hw => by
        unfold sepPack
        change (_ ||| ((sepAxis 2 0x3333333333333333 w <<< 64) ||| _)).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 4 0x0f0f0f0f0f0f0f0f 128 h2 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| ((sepAxis 4 0x0f0f0f0f0f0f0f0f w <<< 128) ||| _))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 8 0x00ff00ff00ff00ff 192 h3 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| ((sepAxis 8 0x00ff00ff00ff00ff w <<< 192) ||| _)))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 16 0x0000ffff0000ffff 256 h4 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| ((sepAxis 16 0x0000ffff0000ffff w <<< 256) ||| _))))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 32 0x00000000ffffffff 320 h5 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| (_ ||| (sepAxis 32 0x00000000ffffffff w <<< 320)))))).testBit j = true
        simp [Nat.testBit_or, hw])

def mapSep (ws : List Nat) : List (Nat × Nat) :=
  List.rec [] (fun w _ ih => (w, sepPack w) :: ih) ws

def forceSepPairs : List Nat → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest)))

theorem forceSepPairs_eq (ws : List Nat) (k : List (Nat × Nat) → Bool) :
    forceSepPairs ws k = k (mapSep ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest))) = _
    rw [forceW_eq, ih]; rfl

def orSepAll (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Nat.lor p.2 ih) ps

def orSepSkip (x : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 x)) ps

def orSepSkip2 (x y : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 y)) ih (Nat.beq p.1 x)) ps

theorem orSepAll_mapSep (ws : List Nat) : orSepAll (mapSep ws) = orSep ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.lor (sepPack w) (orSepAll (mapSep ws)) = Nat.lor (sepPack w) (orSep ws); rw [ih]

theorem orSepSkip_mapSep (x : Nat) (ws : List Nat) :
    orSepSkip x (mapSep ws) = orSep (dropVal true x ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Nat.lor (sepPack w) (orSepSkip x (mapSep ws))) (orSepSkip x (mapSep ws)) (Nat.beq w x) =
      orSep (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws))
    rw [ih]
    cases Nat.beq w x <;> rfl

theorem dropVal_comm (x y : Nat) (l : List Nat) :
    dropVal true y (dropVal true x l) = dropVal true x (dropVal true y l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change dropVal true y (bsel (Nat.beq u x) (dropVal true x us) (u :: dropVal true x us)) =
      dropVal true x (bsel (Nat.beq u y) (dropVal true y us) (u :: dropVal true y us))
    cases hux : Nat.beq u x <;> cases huy : Nat.beq u y
    · simp only [bsel_false]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) =
        bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [huy, hux, bsel_false, bsel_false, ih]
    · simp only [bsel_false, bsel_true]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) = _
      rw [huy, bsel_true, ih]
    · simp only [bsel_true, bsel_false]
      change _ = bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [hux, bsel_true, ih]
    · simp only [bsel_true]; exact ih

theorem orSepSkip2_mapSep (x y : Nat) (ws : List Nat) :
    orSepSkip2 x y (mapSep ws) = orSep (dropVal true y (dropVal true x ws)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (Nat.lor (sepPack w) (orSepSkip2 x y (mapSep ws))) (orSepSkip2 x y (mapSep ws)) (Nat.beq w y))
      (orSepSkip2 x y (mapSep ws)) (Nat.beq w x) =
      orSep (dropVal true y (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws)))
    rw [ih]
    cases hx : Nat.beq w x
    · rw [bsel_false]
      change Bool.rec (Nat.lor (sepPack w) (orSep (dropVal true y (dropVal true x ws))))
        (orSep (dropVal true y (dropVal true x ws))) (Nat.beq w y) =
        orSep (bsel (Nat.beq w y) (dropVal true y (dropVal true x ws)) (w :: dropVal true y (dropVal true x ws)))
      cases Nat.beq w y <;> rfl
    · rw [bsel_true]

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def forceWC (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match w with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceWC_eq (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : forceWC w k = k w := by
  cases w <;> rfl

def closeFallbackV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (st : Nat × List Nat × List (Nat × Nat × Nat)) (sp : Nat) : Bool :=
  Bool.rec true
    (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
    (Nat.beq (Nat.land ep sp) ep)

theorem closeFallbackV4_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : st.2.1.Nodup) {k : Nat} (hk : k ≤ st.1)
    (hlive : LiveBin mask goal k st.2.1.toFinset) :
    closeFallbackV4 mask goal (edgePack mask goal) bounds st (orSep st.2.1) = false := by
  unfold closeFallbackV4
  have hsp : Nat.beq (Nat.land (edgePack mask goal) (orSep st.2.1)) (edgePack mask goal) = true :=
    sepPack_live hgm hlive
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hdp]

def stepLeafV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel1 z spZ baseSp : Nat) (rest : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match cur with
  | (t, code) :: tl =>
    Bool.rec
      (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), cur)
      (Bool.rec
        (match nthBound bounds (Nat.shiftRight code 1) with
         | none => (false, tl)
         | some b => (boundClosesF (fuel1, z :: rest, hist1) b, tl))
        (let dest := Nat.shiftRight code 1
         let ok := Bool.rec false
           (match states dest with
            | none => false
            | some saved => Bool.rec false (eqListN saved.2.1 (insertSortedF z rest)) (Nat.beq saved.1 fuel1))
           (Nat.blt dest count)
         (ok, tl))
        (Nat.beq (Nat.land code 1) 0))
      (Nat.beq tok t)
  | [] =>
    (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), [])

theorem stepLeafV4_ref {mask goal count fuel1 z tok : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {rest : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : (z :: rest).Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k (z :: rest).toFinset)
    (h : (stepLeafV4 mask goal (edgePack mask goal) count bounds states fuel1 z (sepPack z) (orSep rest) rest hist1 tok cur).1 = true) :
    ∃ dest < count, ∃ saved, states dest = some saved ∧ saved.1 = fuel1 ∧ saved.2.1 = insertSorted z rest := by
  have hfb : closeFallbackV4 mask goal (edgePack mask goal) bounds (fuel1, z :: rest, hist1) (Nat.lor (sepPack z) (orSep rest)) = false :=
    closeFallbackV4_open (st := (fuel1, z :: rest, hist1)) hgm hknown hsub hgoals nd hk hlive
  unfold stepLeafV4 at h
  cases cur with
  | nil => dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at h
    cases ht : Nat.beq tok t
    · rw [ht] at h; dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
    · rw [ht] at h; dsimp only at h
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at h; dsimp only at h
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at h; exact Bool.noConfusion h
        | some b =>
          rw [hb] at h; dsimp only at h
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at h
          have h0 := boundCloses_sound (state := (fuel1, z :: rest, hist1)) (hknown b hmem) (hsub b hmem) nd hk hlive
          rw [h0] at h; exact Bool.noConfusion h
      · rw [hev] at h; dsimp only at h
        cases hlt : Nat.blt (Nat.shiftRight code 1) count
        · rw [hlt] at h; exact Bool.noConfusion h
        · rw [hlt] at h; dsimp only at h
          cases hst : states (Nat.shiftRight code 1) with
          | none => rw [hst] at h; exact Bool.noConfusion h
          | some saved =>
            rw [hst] at h; dsimp only at h
            cases hf : Nat.beq saved.1 fuel1
            · rw [hf] at h; exact Bool.noConfusion h
            · rw [hf] at h; dsimp only at h
              rw [eqListN_eq, insertSortedF_eq, beq_iff_eq] at h
              exact ⟨Nat.shiftRight code 1, Nat.blt_eq.mp hlt, saved, hst, Nat.beq_eq.mp hf, h⟩

def checkKeepsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n z spZ spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tokBase : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (ok0, c1) : Bool × List (Nat × Nat) := Bool.rec
    (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1))
  Bool.rec (false, c1)
    (let (ok1, c2) : Bool × List (Nat × Nat) := Bool.rec
       (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
       (true, c1) (Nat.blt fuel n)
     Bool.rec (false, c2)
       (let (ok2, c3) : Bool × List (Nat × Nat) := Bool.rec
          (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
          (true, c2) (Nat.blt fuel n)
        Bool.rec (false, c3)
          (Bool.rec
            (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (Nat.add tokBase 3) c3)
            (true, c3) (Nat.blt fuel (Nat.add n 1)))
          ok2)
       ok1)
    ok0

theorem checkKeepsV4_at {mask goal ep count fuel fuel1 n z spZ spAll spNoA spNoB spNoAB tokBase : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (h : (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
      ws0 wsNoA wsNoB wsNoAB hist1 tokBase cur).1 = true)
    (keepA keepB : Bool) :
    match keepA, keepB with
    | false, false => Nat.blt fuel (n - 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase c).1 = true
    | true, false => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (tokBase + 1) c).1 = true
    | false, true => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (tokBase + 2) c).1 = true
    | true, true => Nat.blt fuel (n + 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (tokBase + 3) c).1 = true := by
  unfold checkKeepsV4 at h
  generalize hp0 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1)) : Bool × List (Nat × Nat)) = p0 at h
  obtain ⟨ok0, c1⟩ := p0
  dsimp only at h
  cases ok0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
      (true, c1) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p1 at h
    obtain ⟨ok1, c2⟩ := p1
    dsimp only at h
    cases ok1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
        (true, c2) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p2 at h
      obtain ⟨ok2, c3⟩ := p2
      dsimp only at h
      cases ok2
      · exact Bool.noConfusion h
      · dsimp only at h
        cases keepA <;> cases keepB
        · cases hw : Nat.blt fuel (n - 1)
          · have hw' : Nat.blt fuel (Nat.sub n 1) = false := hw
            rw [hw'] at hp0; exact Or.inr ⟨cur, congrArg Prod.fst hp0⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp2; exact Or.inr ⟨c2, congrArg Prod.fst hp2⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp1; exact Or.inr ⟨c1, congrArg Prod.fst hp1⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel (n + 1)
          · have hw' : Nat.blt fuel (Nat.add n 1) = false := hw
            rw [hw'] at h; exact Or.inr ⟨c3, h⟩
          · exact Or.inl rfl

def checkOpV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x y rawZ op : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  forceWC (canonF mask rawZ) (fun z =>
    Bool.rec
      (Bool.rec
        (forceWC (sepPack z) (fun spZ =>
          checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
            ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) cur))
        (true, cur) (memN z ws0))
      (true, cur) (Nat.beq z 0))

def check4OpsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x nx y : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (o0, c1) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
  Bool.rec (false, c1)
    (let (o1, c2) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1
     Bool.rec (false, c2)
       (let (o2, c3) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2
        Bool.rec (false, c3)
          (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land nx y) 3 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c3) o2) o1) o0

theorem check4OpsV4_at {mask goal ep count fuel fuel1 n x y spAll spNoA spNoB spNoAB tokAB op : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hop : op < 4)
    (h : (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x (Nat.xor mask x) y
      spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur).1 = true) :
    let z := binOp mask op x y
    z = 0 ∨ ws0.contains z = true ∨
      ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z (sepPack z) spAll spNoA spNoB spNoAB
        ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) c).1 = true := by
  unfold check4OpsV4 at h
  generalize hp0 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur = p0 at h
  obtain ⟨o0, c1⟩ := p0; dsimp only at h
  cases o0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 = p1 at h
    obtain ⟨o1, c2⟩ := p1; dsimp only at h
    cases o1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 = p2 at h
      obtain ⟨o2, c3⟩ := p2; dsimp only at h
      cases o2
      · exact Bool.noConfusion h
      · dsimp only at h
        have extract (rawZ op' : Nat) (c0 : List (Nat × Nat))
            (hz : canon mask rawZ = binOp mask op' x y)
            (hok : (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y rawZ op' spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c0).1 = true) :
            binOp mask op' x y = 0 ∨ ws0.contains (binOp mask op' x y) = true ∨
              ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n (binOp mask op' x y) (sepPack (binOp mask op' x y))
                spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB ((binOp mask op' x y, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op') 2) c).1 = true := by
          unfold checkOpV4 at hok
          rw [forceWC_eq, canonF_eq, hz] at hok
          cases h0 : Nat.beq (binOp mask op' x y) 0
          · rw [h0] at hok; dsimp only at hok
            cases hm : memN (binOp mask op' x y) ws0
            · rw [hm] at hok; dsimp only at hok
              rw [forceWC_eq] at hok
              exact Or.inr (Or.inr ⟨c0, hok⟩)
            · rw [memN_eq] at hm; exact Or.inr (Or.inl hm)
          · exact Or.inl (Nat.beq_eq.mp h0)
        rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3) with rfl | rfl | rfl | rfl
        · exact extract _ 0 cur rfl (congrArg Prod.fst hp0)
        · exact extract _ 1 c1 rfl (congrArg Prod.fst hp1)
        · exact extract _ 2 c2 rfl (congrArg Prod.fst hp2)
        · exact extract _ 3 c3 rfl h

def loopB_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n a x nx spAll spNoA : Nat) (ws0 wsNoA : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, b, cur =>
    let y := getDN ws0 b
    let wsNoB := dropValF true y ws0
    let wsNoAB := dropValF true y wsNoA
    forceWC (orSepSkip y ps) (fun spNoB =>
      forceWC (orSepSkip2 x y ps) (fun spNoAB =>
        let tokAB := Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2
        let (ok, cur1) := check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
        Bool.rec (false, cur1) (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem (Nat.add b 1) cur1) ok))

theorem loopB_V4_at {mask goal ep count fuel fuel1 n a x nx spAll spNoA : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem b0 b : Nat} {cur : List (Nat × Nat)}
    (hb1 : b0 ≤ b) (hb2 : b < b0 + rem)
    (h : (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem b0 cur).1 = true) :
    let y := getDN ws0 b
    ∃ c, (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA
      (orSepSkip y ps) (orSepSkip2 x y ps) ws0 wsNoA (dropValF true y ws0) (dropValF true y wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) c).1 = true := by
  induction rem generalizing b0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopB_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx (getDN ws0 b0) spAll spNoA
      (orSepSkip (getDN ws0 b0) ps) (orSepSkip2 x (getDN ws0 b0) ps) ws0 wsNoA
      (dropValF true (getDN ws0 b0) ws0) (dropValF true (getDN ws0 b0) wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b0) 2) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : b = b0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change b0 + 1 ≤ b; omega) (by change b < (b0 + 1) + r; omega) h

def loopA_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n spAll : Nat) (ws0 : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, a, cur =>
    let x := getDN ws0 a
    let wsNoA := dropValF true x ws0
    forceWC (Nat.xor mask x) (fun nx =>
      forceWC (orSepSkip x ps) (fun spNoA =>
        let (ok, cur1) := loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) cur
        Bool.rec (false, cur1) (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem (Nat.add a 1) cur1) ok))

theorem loopA_V4_at {mask goal ep count fuel fuel1 n spAll : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem a0 a : Nat} {cur : List (Nat × Nat)}
    (ha1 : a0 ≤ a) (ha2 : a < a0 + rem)
    (h : (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem a0 cur).1 = true) :
    let x := getDN ws0 a
    ∃ c, (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x (Nat.xor mask x) spAll
      (orSepSkip x ps) ws0 (dropValF true x ws0) ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) c).1 = true := by
  induction rem generalizing a0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopA_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : loopB_V4 mask goal ep count bounds states fuel fuel1 n a0 (getDN ws0 a0) (Nat.xor mask (getDN ws0 a0)) spAll
      (orSepSkip (getDN ws0 a0) ps) ws0 (dropValF true (getDN ws0 a0) ws0) ps hist (Nat.sub n (Nat.add a0 1)) (Nat.add a0 1) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : a = a0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change a0 + 1 ≤ a; omega) (by change a < (a0 + 1) + r; omega) h

def dagCheckNodeV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (cursors : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, hist) =>
    forceWs ws (fun ws0 =>
      let n := lenN ws0
      Bool.rec
        (Bool.rec
          (Bool.rec false
            (forceSepPairs ws0 (fun ps =>
              forceW (orSepAll ps) (fun spAll =>
                (loopA_V4 mask goal ep count bounds states fuel (Nat.sub fuel 1) n spAll ws0 ps hist n 0 (cursors (Nat.add i 1))).1)))
            (Nat.blt n 17))
          true (Nat.beq fuel 0))
        false (memN goal ws0))

def stepRootV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (ws : List Nat) (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  Bool.rec
    (match cur with
     | (t, code) :: tl =>
       Bool.rec
         (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), cur)
         (Bool.rec
           (match nthBound bounds (Nat.shiftRight code 1) with
            | none => (false, tl)
            | some b => (boundClosesF (fuel, ws, []) b, tl))
           (let dest := Nat.shiftRight code 1
            let ok := Bool.rec false
              (match states dest with
               | none => false
               | some saved => Bool.rec false (eqListN saved.2.1 ws) (Nat.beq saved.1 fuel))
              (Nat.blt dest count)
            (ok, tl))
           (Nat.beq (Nat.land code 1) 0))
         (Nat.beq tok t)
     | [] =>
       (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), []))
    (true, cur) (Nat.blt (Nat.add fuel 1) (lenN ws))

def loopRootsV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (stock : List Nat) : Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, tok, cur =>
    let ws := subsetWordsF stock tok
    let (ok, cur1) := stepRootV4 mask goal ep count fuel bounds states ws tok cur
    Bool.rec (false, cur1) (loopRootsV4 mask goal ep count fuel bounds states stock rem (Nat.add tok 1) cur1) ok

def dagCheckRootsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (rootCur : List (Nat × Nat)) (stock : List Nat) (fuel : Nat) : Bool :=
  (loopRootsV4 mask goal ep count fuel bounds states stock (Nat.shiftLeft 1 (lenN stock)) 0 rootCur).1

theorem loopRootsV4_at {mask goal ep count fuel : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {stock : List Nat} {rem t0 tok : Nat} {cur : List (Nat × Nat)}
    (ht1 : t0 ≤ tok) (ht2 : tok < t0 + rem)
    (h : (loopRootsV4 mask goal ep count fuel bounds states stock rem t0 cur).1 = true) :
    ∃ c, (stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock tok) tok c).1 = true := by
  induction rem generalizing t0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopRootsV4 at h; dsimp only at h
    cases hp : stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock t0) t0 cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : tok = t0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change t0 + 1 ≤ tok; omega) (by change tok < (t0 + 1) + r; omega) h

theorem dagAllNodesV4 {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal (edgePack mask goal) bounds count
      (dagTrace mask stock fuel forest) cursors i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNodeV4 at hchk
    rw [htr] at hchk; dsimp only at hchk
    rw [forceWs_eq, lenN_eq, memN_eq] at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hchk; exact Bool.noConfusion hchk
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      cases hcg : ws.contains goal
      · rw [hcg] at hchk; dsimp only at hchk
        have hrem0 : Nat.beq rem 0 = false := beq_false_ne hrem_pos
        rw [hrem0] at hchk; dsimp only at hchk
        cases h17 : Nat.blt ws.length 17
        · rw [h17] at hchk; exact Bool.noConfusion hchk
        · rw [h17] at hchk; dsimp only at hchk
          rw [forceSepPairs_eq, forceW_eq] at hchk
          have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
          have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
          obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
          obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
          have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
          have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
              ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
                ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
                ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
                binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
                LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                  (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
            by_cases hlt : ia0 < ib0
            · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
                by simp only [hlt, ite_true]; exact hea0,
                by simp only [hlt, ite_true]; exact heb0,
                by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
            · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
              have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                  dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
                ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
              exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
                by simp only [hlt, ite_false]; exact heb0,
                by simp only [hlt, ite_false]; exact hea0,
                by rw [hea0, heb0, hopEq],
                by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
          obtain ⟨cA, hB⟩ := loopA_V4_at (a := a) (Nat.zero_le a) (by omega) hchk
          obtain ⟨cB, hO⟩ := loopB_V4_at (b := b) (by change a + 1 ≤ b; omega) (by change b < (a + 1) + (ws.length - (a + 1)); omega) hB
          simp only [getDN_eq, dropValF_eq, orSepAll_mapSep, orSepSkip_mapSep, orSepSkip2_mapSep] at hO
          set x := ws.getD a 0
          set y := ws.getD b 0
          set z := binOp mask op x y
          have hznz : z ≠ 0 := hzeq.symm ▸ hz0
          have hznm : ws.contains z = false := by
            cases h : ws.contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
          rcases check4OpsV4_at hop_lt hO with hz' | hcm | ⟨cK, hK⟩
          · exact hznz hz'
          · rw [hznm] at hcm; exact Bool.noConfusion hcm
          · have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
            have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
            have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
            have hzNotW : z ∉ ws := fun hm => by
              have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
            have hdropComm : dropVal true y (dropVal true x ws) = dropVal true x (dropVal true y ws) :=
              dropVal_comm x y ws
            set rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
            have hnd_u : (z :: rest).Nodup :=
              List.nodup_cons.mpr ⟨fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1,
                dropVal_nodup (dropVal_nodup nd)⟩
            have hset_u : (z :: rest).toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
              ext w; simp only [rest, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, ← dropVal_toFinset]
            have hlive_u : LiveBin mask goal k' (z :: rest).toFinset := by rwa [hset_u]
            have hset_s : (insertSorted z rest).toFinset = (z :: rest).toFinset := by
              ext w; simp only [List.mem_toFinset, insertSorted_mem, List.mem_cons]
            have hlive_s : LiveBin mask goal k' (insertSorted z rest).toFinset := by rwa [hset_s]
            have hlen' : (insertSorted z rest).length =
                ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) :=
              list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
            have hcard' : (insertSorted z rest).length ≤ rem := by
              have hnd_s : (insertSorted z rest).Nodup :=
                insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
              have := liveBin_card_le hlive_s
              rw [List.toFinset_card_of_nodup hnd_s] at this; omega
            have h2len : 2 ≤ ws.length := by
              have hsub2 : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                · exact List.mem_toFinset.mpr hxM
                · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hyM
              have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
              have hc := Finset.card_le_card hsub2
              rw [List.toFinset_card_of_nodup nd] at hc; omega
            have hka := checkKeepsV4_at hK keepA keepB
            have finish {tok' : Nat} {c' : List (Nat × Nat)}
                (hstep : (stepLeafV4 mask goal (edgePack mask goal) count bounds (dagTrace mask stock fuel forest)
                  (Nat.sub rem 1) z (sepPack z) (orSep rest) rest ((z, x, y) :: hist) tok' c').1 = true) : False := by
              obtain ⟨dest, hdest, saved, htr2, hfEq, hwEq⟩ :=
                stepLeafV4_ref hgm hknown hsub hgoals hnd_u (k := k') (by change k' ≤ rem - 1; omega) hlive_u hstep
              exact ih (rem - 1) (by omega) dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive_s)
            cases keepA <;> cases keepB
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false] at hlen'; omega
              · rw [hdropComm] at hst
                exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [ite_true] at hlen'; omega
              · exact finish hst
      · rw [hcg] at hchk; exact Bool.noConfusion hchk

theorem lowerDagV4 {mask goal ep fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hep : ep = edgePack mask goal)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsV4 mask goal ep count bounds
      (dagTraceF mask stock fuel forest) (cursors 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal ep bounds count
      (dagTraceF mask stock fuel forest) cursors i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  subst hep
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  unfold dagCheckRootsV4 at hroots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hroots
  obtain ⟨c, hsr⟩ := loopRootsV4_at (tok := tok) (Nat.zero_le tok) (by omega) hroots
  rw [subsetWordsF_eq] at hsr
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  have hcard : (subsetWords stock tok).length ≤ fuel + 1 := by
    have := liveBin_card_le hlive'
    rw [List.toFinset_card_of_nodup hnd] at this; omega
  have hnw : Nat.blt (Nat.add fuel 1) (lenN (subsetWords stock tok)) = false := by
    rw [lenN_eq]
    cases h : Nat.blt (Nat.add fuel 1) (subsetWords stock tok).length
    · rfl
    · have hlt' : fuel + 1 < (subsetWords stock tok).length := Nat.blt_eq.mp h
      omega
  have hfb := closeFallbackV4_open (st := (fuel, subsetWords stock tok, [])) hgm hknown hsub hgoals hnd (k := k) (by omega) hlive'
  unfold stepRootV4 at hsr
  rw [hnw] at hsr; dsimp only at hsr
  cases c with
  | nil => dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at hsr
    cases ht : Nat.beq tok t
    · rw [ht] at hsr; dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
    · rw [ht] at hsr; dsimp only at hsr
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at hsr; dsimp only at hsr
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at hsr; exact Bool.noConfusion hsr
        | some b =>
          rw [hb] at hsr; dsimp only at hsr
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at hsr
          have h0 := boundCloses_sound (state := (fuel, subsetWords stock tok, [])) (hknown b hmem) (hsub b hmem) hnd (k := k) (by omega) hlive'
          rw [h0] at hsr; exact Bool.noConfusion hsr
      · rw [hev] at hsr; dsimp only at hsr
        cases hltc : Nat.blt (Nat.shiftRight code 1) count
        · rw [hltc] at hsr; exact Bool.noConfusion hsr
        · rw [hltc] at hsr; dsimp only at hsr
          cases htr2 : dagTrace mask stock fuel forest (Nat.shiftRight code 1) with
          | none => rw [htr2] at hsr; exact Bool.noConfusion hsr
          | some saved =>
            rw [htr2] at hsr; dsimp only at hsr
            cases hf : Nat.beq saved.1 fuel
            · rw [hf] at hsr; exact Bool.noConfusion hsr
            · rw [hf] at hsr; dsimp only at hsr
              rw [eqListN_eq, beq_iff_eq] at hsr
              exact dagAllNodesV4 hgm hknown hsub hgoals snd hnodes fuel (Nat.shiftRight code 1) saved
                (Nat.blt_eq.mp hltc) htr2 (Nat.beq_eq.mp hf) k (by omega) (hsr ▸ hlive')

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackListAux (data off w wMask tokBits tokMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let code := Nat.land (Nat.shiftRight data (Nat.mul (Nat.add off k) w)) wMask
    unpackListAux data off w wMask tokBits tokMask k ((Nat.land code tokMask, Nat.shiftRight code tokBits) :: acc)

def unpackCursorV4 (index data idxW idxMask sizeBits sizeMask tokBits tokMask w wMask : Nat) :
    Nat → List (Nat × Nat) :=
  fun parent =>
    let entry := Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask
    let sz := Nat.land entry sizeMask
    let off := Nat.shiftRight entry sizeBits
    unpackListAux data off w wMask tokBits tokMask sz []

def m_0 : Nat := 0x808080808080808
def s_0 : List Nat := [0x8000800080008, 0x80800000808, 0x8080808]
def g_0 : Nat := 0x800080808
def ep_0 : Nat := 0x8080000000008000008000000000800080000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x808080808080808 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x808080808080808 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
theorem gl_0 : ∀ b ∈ bds_0, canon b.1 g_0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_0] at hb
def cur_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_0 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV4 m_0 g_0 ep_0 1 bds_0 (dagTraceF m_0 s_0 3 f_0) (cur_0 0) s_0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0 : treeBlockF 0 1 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) = true := by decide +kernel
theorem nc_0 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) i = true := fun _ h1 h2 => treeBlockF_at nb_0 h1 h2
theorem lb_0 : LowerBin m_0 s_0 g_0 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_0 kn_0 sub_0 gl_0 rc_0 nc_0

def m_1 : Nat := 0xc000c000c000c00
def s_1 : List Nat := [0x400040004000400, 0xc0000000c00, 0xc000c00]
def g_1 : Nat := 0x40004000c00
def ep_1 : Nat := 0x400080000000400000008000000000000000000000000000000000000000000000000000000040004000000
theorem epk_1 : ep_1 = edgePack 0xc000c000c000c00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc000c000c000c00 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1] at hb
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_1 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 1 bds_1 (dagTraceF m_1 s_1 3 f_1) (cur_1 0) s_1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1 : treeBlockF 0 1 (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) i = true := fun _ h1 h2 => treeBlockF_at nb_1 h1 h2
theorem lb_1 : LowerBin m_1 s_1 g_1 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0xc0c00000c0c0000
def s_2 : List Nat := [0x404000004040000, 0xc0000000c0000, 0xc0c0000]
def g_2 : Nat := 0x40000040c0000
def ep_2 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000000
theorem epk_2 : ep_2 = edgePack 0xc0c00000c0c0000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc0c00000c0c0000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_2] at hb
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_2 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 1 bds_2 (dagTraceF m_2 s_2 3 f_2) (cur_2 0) s_2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2 : treeBlockF 0 1 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) i = true := fun _ h1 h2 => treeBlockF_at nb_2 h1 h2
theorem lb_2 : LowerBin m_2 s_2 g_2 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0x4444444400000000
def s_3 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_3 : Nat := 0x4044400000000
def ep_3 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x4444444400000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_3] at hb
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_3 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 1 bds_3 (dagTraceF m_3 s_3 3 f_3) (cur_3 0) s_3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3 : treeBlockF 0 1 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) i = true := fun _ h1 h2 => treeBlockF_at nb_3 h1 h2
theorem lb_3 : LowerBin m_3 s_3 g_3 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xc0c0c0c00000000
def s_4 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_4 : Nat := 0x4040c00000000
def ep_4 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_4 : ep_4 = edgePack 0xc0c0c0c00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_4 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 1 bds_4 (dagTraceF m_4 s_4 3 f_4) (cur_4 0) s_4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4 : treeBlockF 0 1 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) i = true := fun _ h1 h2 => treeBlockF_at nb_4 h1 h2
theorem lb_4 : LowerBin m_4 s_4 g_4 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xcc00cc00000000
def s_5 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_5 : Nat := 0x4004c00000000
def ep_5 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_5 : ep_5 = edgePack 0xcc00cc00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_5] at hb
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_5 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 1 bds_5 (dagTraceF m_5 s_5 3 f_5) (cur_5 0) s_5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5 : treeBlockF 0 1 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) i = true := fun _ h1 h2 => treeBlockF_at nb_5 h1 h2
theorem lb_5 : LowerBin m_5 s_5 g_5 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xcccc00000000
def s_6 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_6 : Nat := 0x44c00000000
def ep_6 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_6 : ep_6 = edgePack 0xcccc00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_6] at hb
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_6 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 1 bds_6 (dagTraceF m_6 s_6 3 f_6) (cur_6 0) s_6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6 : treeBlockF 0 1 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) i = true := fun _ h1 h2 => treeBlockF_at nb_6 h1 h2
theorem lb_6 : LowerBin m_6 s_6 g_6 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xf0f000000000000
def s_7 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_7 : Nat := 0x107000000000000
def ep_7 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_7 : ep_7 = edgePack 0xf0f000000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_7 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 1 bds_7 (dagTraceF m_7 s_7 3 f_7) (cur_7 0) s_7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7 : treeBlockF 0 1 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) i = true := fun _ h1 h2 => treeBlockF_at nb_7 h1 h2
theorem lb_7 : LowerBin m_7 s_7 g_7 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xff000000000000
def s_8 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_8 : Nat := 0x17000000000000
def ep_8 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_8 : ep_8 = edgePack 0xff000000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_8 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 1 bds_8 (dagTraceF m_8 s_8 3 f_8) (cur_8 0) s_8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8 : treeBlockF 0 1 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) i = true := fun _ h1 h2 => treeBlockF_at nb_8 h1 h2
theorem lb_8 : LowerBin m_8 s_8 g_8 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x4444444444444444
def s_9 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_9 : Nat := 0x4044404040444
def ep_9 : Nat := 0x400000000000440000000400004004000000040000404000404040000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x4444444444444444 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_9 : ∀ b ∈ bds_9, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x8888888888888888
def s_10 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_10 : Nat := 0x800080808
def ep_10 : Nat := 0x8080000000008000008000000000800080000000000080008080800000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x8888888888888888 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xa0a0a0a0a0a0a0a
def s_11 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_11 : Nat := 0x2000a000a0a0a
def ep_11 : Nat := 0x80a000000000800000a000002000a000a0000000000000000000000020000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0xa0a0a0a0a0a0a0a g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xc0c0c0c0c0c0c0c
def s_12 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_12 : Nat := 0x4040c040c0c0c
def ep_12 : Nat := 0x408080000000408000008000004000800080000000000000000000000000000000000000004040004000000
theorem epk_12 : ep_12 = edgePack 0xc0c0c0c0c0c0c0c g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_12_1 (Nat.sub p 32)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 43 bds_12 (dagTraceF m_12 s_12 6 f_12) (cur_12 0) s_12 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 43 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := nj_12_1
theorem lb_12 : LowerBin m_12 s_12 g_12 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcc00cc00cc00cc
def s_13 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_13 : Nat := 0x4004c000c004c
def ep_13 : Nat := 0x800000000004800000040000000000000000000040008000c000800000000000000000004004000000040
theorem epk_13 : ep_13 = edgePack 0xcc00cc00cc00cc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcc00cc00cc00cc00
def s_14 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_14 : Nat := 0x40004000c00
def ep_14 : Nat := 0x4000800000004000000080000000000000000000000040004000c0000000000000000000000040004000000
theorem epk_14 : ep_14 = edgePack 0xcc00cc00cc00cc00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf000f000f000f00
def s_15 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_15 : Nat := 0x100050005000f00
def ep_15 : Nat := 0x4000a000000040000000a000000000000000000000000000000000001000000000000000100050005000000
theorem epk_15 : ep_15 = edgePack 0xf000f000f000f00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccc0000cccc
def s_16 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_16 : Nat := 0x44c00000c4c
def ep_16 : Nat := 0x800000000000000000000000048000000400000040800000c0800000000000000000000044000000040
theorem epk_16 : ep_16 = edgePack 0xcccc0000cccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcccc0000cccc0000
def s_17 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_17 : Nat := 0x40000040c0000
def ep_17 : Nat := 0x40800000000000000000000000400000008000000040000040c000000000000000000000004000004000000
theorem epk_17 : ep_17 = edgePack 0xcccc0000cccc0000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f00000f0f0000
def s_18 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_18 : Nat := 0x1070000050f0000
def ep_18 : Nat := 0x4080000000000000000000000060000000a0000000000000000000001020000000000000104000005000000
theorem epk_18 : ep_18 = edgePack 0xf0f00000f0f0000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff000000ff0000
def s_19 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_19 : Nat := 0x170000001f0000
def ep_19 : Nat := 0x800000000000000000000000000000000000000060000000e000000120000001000000014000000100000
theorem epk_19 : ep_19 = edgePack 0xff000000ff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_19 : ∀ b ∈ bds_19, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x5555555500000000
def s_20 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_20 : Nat := 0x1115155500000000
def ep_20 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_20 : ep_20 = edgePack 0x5555555500000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_20 : ∀ b ∈ bds_20, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccc
def s_21 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_21 : Nat := 0x40c0c4c
def ep_21 : Nat := 0x840000000000008004000000000040c0c0800000000000000000000000004000040
theorem epk_21 : ep_21 = edgePack 0xcccccccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_21_2 (Nat.sub p 64)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 64 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := nj_21_1
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xcccccccc00000000
def s_22 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_22 : Nat := 0x4044c00000000
def ep_22 : Nat := 0x448000000000004004800000000000404080000000000000000000000000004044000000000
theorem epk_22 : ep_22 = edgePack 0xcccccccc00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_4
  · exact lb_5
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_22_1 (Nat.sub p 32)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 43 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 43 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := nj_22_1
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00000000
def s_23 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_23 : Nat := 0x17005f00000000
def ep_23 : Nat := 0x480000000000000000000000000006000a0000000000120000000000000014005000000000
theorem epk_23 : ep_23 = edgePack 0xff00ff00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffff00000000
def s_24 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_24 : Nat := 0x155f00000000
def ep_24 : Nat := 0x4a000000000000040a0000000000001000000000000000155000000000
theorem epk_24 : ep_24 = edgePack 0xffff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_24 : ∀ b ∈ bds_24, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff000000000000
def s_25 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_25 : Nat := 0x1117000000000000
def ep_25 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_25 : ep_25 = edgePack 0xffff000000000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_25 : ∀ b ∈ bds_25, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x5555555555555555
def s_26 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_26 : Nat := 0x1115155515151555
def ep_26 : Nat := 0x400000000000440000000400004004000000040000404000404040011101000101010000000000000000000
theorem epk_26 : ep_26 = edgePack 0x5555555555555555 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_26 : ∀ b ∈ bds_26, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 5 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xaaaaaaaaaaaaaaaa
def s_27 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_27 : Nat := 0x2000a000a0a0a
def ep_27 : Nat := 0x80a000000000800000a000002000a000a00000002000a000a0a0a00020000000000000000000000000000
theorem epk_27 : ep_27 = edgePack 0xaaaaaaaaaaaaaaaa g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_27 : ∀ b ∈ bds_27, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xcccccccccccccccc
def s_28 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_28 : Nat := 0x4044c040c0c4c
def ep_28 : Nat := 0x40808000000044800000840000400480008004000040408040c0c0800000000000000000004044004000040
theorem epk_28 : ep_28 = edgePack 0xcccccccccccccccc g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 7, g_12), (m_22, s_22, 7, g_22), (m_13, s_13, 5, g_13), (m_16, s_16, 5, g_16), (m_14, s_14, 5, g_14), (m_17, s_17, 5, g_17), (m_10, s_10, 5, g_10), (m_9, s_9, 5, g_9), (m_21, s_21, 6, g_21)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_22
  · exact lb_13
  · exact lb_16
  · exact lb_14
  · exact lb_17
  · exact lb_10
  · exact lb_9
  · exact lb_21
theorem sub_28 : ∀ b ∈ bds_28, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x209cd78d35bd4c69ab57cd4559352fcd42730f32d32550a2cd1f134564c0feb415d4002a80001 0x2c5f4c5e2c5d0b5f0b5b0b570b530b4f0b4d0b4b0b490b470b450b430b412a5b6a5a2a592a572a562a532a512a472a462a450a3f0a3e0a3b0a370a330a32695f695b69576953294f294d294b59492947394529432941093f093b09370933292f292b29272923185f185b18571853184f184d184b18491847184518431841083f083e083b083708330832182f182b18271823181f181b181718130c5f0c5b0c590c570c530c512b5f6b5e2b5d2b572b554b534b520b4f0b4b0b470b432a572a562a550a4f0a4e0a4b0a4a0a470a460a430a424a3f4a3e4a3d695f795b79576953094f094b09470943493f293b29374933492f392d492b59294927392549234921185f185b18571853084f084e084b084708430842183f183b18371833182f182d182b18291827182518231821181f181b181718132c5f2c5e4c5d0b5f0b5d0b5b0b590b570b550b530b510b4f0b4b0b470b432a5f2a5e2a5d2a4f2a4e2a4b2a492a436a422a41c2400a3f0a3b0a370a33295f395d295b29592957295529535951694f794b79476943093f093b09370933292f292b29272923185f185d185b18591857185518531851184f184b18471843083f083e083b083708330832182f182b18271823181f181b181718130b4f0b4b0b490b470b430b412a4f2a4e4a4d0a3f0a3b0a370a33294f294b29472943093f093b09370933492f492b49274923184f184b18471843083f083e083b083708330832182f182b182a182748261823181f181b181718130c5f0c5b0c590c570c530c512b5f2b5d4b5b4b5a2b576b562b55c3540b4f0b4e0b4b0b470b430b422a5f2a5e2a5d0a4f0a4e0a4b0a4a0a470a460a430a424a3f4a3e4a3d695f695b69576953094f094b09470943493f293b29374933492f392d492b59294927392549234921185f185b18571853084f084e084b084708430842183f183b18371833182f182d182b182a18291828182748261825882418231821181f181b181718133c5f5c5e3c5d0b5f0b5b0b570b530b4f0b4d0b4b0b490b470b450b430b416a5f6a5b6a576a533a4f2a4d3a4b4a493a472a453a433a410a3f0a3b0a370a33395b695a39593957395639533951394739463945093f093e093b093709330932392f392b39273923185f185b18571853184f184d184b18491847184518431841083f083e083b083708330832182f182b18271823181f181b181718130c5f0c5b0c590c570c530c516b5f7b5b7b576b530b4f0b4b0b470b433a5f6a5e3a5d3a573a555a535a520a4f0a4b0a470a433a3f5a3b3a375a33395739563955094f094e094b094a0947094609430942593f493e593b293a5937293659334932592f592e592d185f185b18571853084f084e084b084708430842183f183b18371833182f182b18271823181f181d181b181918171815181318113c5f3c5e5c5d0b5f0b5d0b5b0b590b570b550b530b510b4f0b4b0b470b433a5f2a5d3a5b3a593a572a553a534a516a4f7a4b7a476a430a3f0a3b0a370a33395f395e395d394f394e394b39493943694239417140093f093b09370933392f392b39273923185f185d185b18591857185518531851184f184b18471843083f083e083b083708330832182f182b18271823181f181b181718130b4f0b4b0b490b470b430b413a4f3a4b3a473a430a3f0a3b0a370a33394f394e594d093f093b09370933592f592b59275923184f184b18471843083f083e083b083708330832182f182b18271823181f181b181a1817581618130c5f0c5b0c590c570c530c516b5f6b5b6b576b530b4f0b4b0b470b433a5f3a5d5a5b5a5a3a576a563a5572540a4f0a4e0a4b0a470a430a423a3f5a3b3a375a33395f395e395d094f094e094b094a0947094609430942593f493e593b293a5937293659334932592f592e592d185f185b18571853084f084e084b084708430842183f183b18371833182f182b18271823181f181d181b181a181918181817581618158814181318110c5f0c5b0c570c532b5f4b5b2b574b530b4f0b4b0b470b433a5f6a5e3a5b3a5a3a577a563a533a520a4f0a4e0a4b0a4a0a470a460a430a423a3f4a3e3a3d395f395b39573953094f094e094b094709430942293b293a39392937293639333931292729262925185f185b18571853084f084e084b084708430842183f183b18371833182f182d182b18291827182518231821181f181b181718130c5f0c5b0c570c532b5f2b5b2b572b530b4f0b4e0b4b0b470b430b423a5f5a5b3a575a530a4f0a4b0a470a432a3f2a3e3a3d2a372a352a332a32295f695e295b295a2957795629532952094f094e094b094a0947094609430942293729362935292f492e292d185f185b18571853084f084e084b084708430842183f183b18371833182f182b18271823181f181d181b181918171815181318110c5f0c5b0c570c532b5f2b5e2b5b7b5a2b572b562b536b520b4f0b4e0b4b0b4a0b470b460b430b422a5f2a5b2a572a530a4f0a4b0a470a432a3f2a3e2a3d395f395b39573953094f094b09470943293f293e393d292f292e292b29292923292239212120185f185b18571853084f084e084b084708430842183f183d183b18391837183518331831182f182b18271823181f181b181718130b4f0b4b0b470b432a4f2a4b2a472a430a3f0a3e0a3b0a370a330a32494f494b49474943093f093b09370933292f292e492d184f184b18471843083f083e083b083708330832182f182b18271823181f181b181a1817481618130c5f0c5b0c570c532b5f4b5b2b574b530b4f0b4e0b4b0b470b430b423a5f5a5b3a575a530a4f0a4e0a4b0a470a430a423a3f3a3d2a3b2a3a2a372a363a352234495f695e495b495a4957795649534952094f094e094b094a0947094609430942393f393e393d292f292e292d185f185b18571853084f084e084b084708430842183f183b18371833182f182b18271823181f181d181b181a181918181817481618158814181318110b4f0b4b0b470b43f24fe24bd247b2430a3f0a3b0a370a33a14f914b81476143093f093b09370933512f412b31271123184f184b18471843083f083e083b083708330832182f182b18271823181f181b18171813001f 18 262143 7 127 11 2047 16 65535
def f_28 : Nat → Nat × Nat := unpackForestF 0x193c64b191f354190c54f152c547795054314bc52b149ca34148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 16 bds_28 (dagTraceF m_28 s_28 8 f_28) (cur_28 0) s_28 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 16 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 16 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 16 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 16 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f
def s_29 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_29 : Nat := 0x107050f050f0f0f
def ep_29 : Nat := 0x4080a000000040800000a000006000a000a0000000000000000000001020000000000000104050005000000
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 7, g_12)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 7 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff00ff00ff00ff
def s_30 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_30 : Nat := 0x17005f001f005f
def ep_30 : Nat := 0x80000000000480000004000000000000000000006000a000e000a00120000001000000014005000100050
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff00ff00ff00ff00
def s_31 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_31 : Nat := 0x1100150015001f00
def ep_31 : Nat := 0x4000a000000040000000a0000000000000000000000040004000e0011001000100010001100150015001000
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff00 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_14
  · exact lb_15
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0x1531e288e35c03a803971b4a0d05c64282c0817030a81402262411106b80750072e1e940e2b869502890160b090481820071c0a8c020201920089201d3e069c074b03a381d0c0e840e4f07258391c1c86063f031d818dc0c66f94f74a5b051d4286053f029d814dc0a660d2f0697034ac1a4e0d2306912613d109660472021810fc087604370219830bc185c0c2b06138308c1844381f180d8805c1026001f 13 8191 6 63 10 1023 17 131071
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dd2ed22c2ec22 3 7 3 7 10 1023 12 4095
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_31_1 (Nat.sub p 32)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x74e0a9fe5102a5e75ccca191732280547a8316082a0a0543089f2110225b75c6ca0d571aa804474858a4812120443083e106cb1804171a402490209801f 5 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 33 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 33 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 33 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 33 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 33 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 33 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := nj_31_1
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000ffff
def s_32 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_32 : Nat := 0x155f00001f5f
def ep_32 : Nat := 0xa0000000000000000000000004a000000400000040a00000e0a00001000000010000000155000001050
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_16
theorem sub_32 : ∀ b ∈ bds_32, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff0000ffff0000
def s_33 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_33 : Nat := 0x11170000151f0000
def ep_33 : Nat := 0x4080000000000000000000000060000000a000000060000040e000011120000101000001114000015100000
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff0000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_25, s_25, 5, g_25)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_18
  · exact lb_19
  · exact lb_25
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x3701 0x1d3ce967473a1b93dc96e4772198fcc76637319d53ea97547aa194fca76537299b4bda5cd2b693b48da45c4fe25f11f88643f21d90e886e436219b0bd85cc2b613b08d84541fa0dd05e82601f 7 127 6 63 10 1023 13 8191
def f_33 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 1 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 1 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff
def s_34 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_34 : Nat := 0x151f1f5f
def ep_34 : Nat := 0xa4000000000000a004000000000040e0e0a00000000101010000000000015101050
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_21
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 6 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x1117155f00000000
def ep_35 : Nat := 0x448000000000006004a000000000006040a0000000011121000000000001114155000000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 7, g_22)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_22
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 7 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x6666666666666666
def s_36 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_36 : Nat := 0x6044604060646
def ep_36 : Nat := 0x400020000000440000002400006004200020040000604020406060200000000000000000000000000000000
theorem epk_36 : ep_36 = edgePack 0x6666666666666666 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_3, s_3, 4, g_3)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_9
  · exact lb_3
theorem sub_36 : ∀ b ∈ bds_36, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06d03681b40d02e60b301980c61e10b081840c205d12d85681b405a02d01641a82d3069814c0a60520668b3409612d780d8001 0x1e4580031401d24c0709001b04c038130018100029701825405c0900703400604014358002d4013348048d00018180200500c1380305200f1580025400e1400344e00b0380184c006148024560009500204c0071280140c0032580020b000a5e0069682425908896001a5600294801a510029402024e07c9281a2460649081623e0548e8112360408c80192e0064b40085e0021480a04e0061080183a0100d80202e0060b40201e0060640181200604400b4fa94d2e99347002d0c00a4fa3492e8424700290e7623f9a08ee452378688cc0094f82452e0114700250df713f7984edbc1376984cd8a12f5c04ad561274c448c0084f00612c0184700210d2c03f3d00f80183b3b80dc018333140c8b902f0060ac9b02a22809c3202600608c2501f00606c0101700604c0001f 13 8191 6 63 11 2047 22 4194303
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806c03505a41d206903307980ca0e5032818c2754b809b82d426a03309980c42600b001704b8058112687863810850400104002 0x3e4907a8c0f09a0055c3a2a8724f0d4081a9243407801d3e1da5c234700e860193e0d25c124700c87008fdf51f3da3b7646eea8cdbd190054f6e296da51c02a1b593f69276c24dd709980d2f01a5c034b40227ac04b5508e0110d501fa803b4a06e8a0cd1017a182b3f04e7608ce00f9b81b3602e6604ca42600c300d02836130062000c2817048030e09c120401429098360d05c1e1382400abc0356806ab005523129c60528bca3171422d27c584e8ac9b1513201a5c034b4062d00c562809c03108061d1303601854030a4081300c210202c03054071e0053c03078014803c2700c4201874120d80c1700c290184403084020d1181600eb842d50060c06814 13 8191 6 63 10 1023 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x88441dae87438596c8642e970b85c2e146a05028140a03b1a4d0683092c90411c8e06206 0x4ae60154be27978062e80a5a230012b96c0f2c81a5715cac2a14cd02901e510349e8b00314271264d240982992c502381a4713092681200b23012270247c060f40c211ac00b508269100d00389e3c020 9 511 3 7 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4254942419024090240799d1741c1701c06c51a3c8f03c0c3300b1284a028082200801c40700000 0x7c23ee047bfc49bf092fc13cf48b00314339267914cf0099dc10381a674234e2469ccd2b91a36c23dca46b9c4fb809e8192a0324d4c0e6481880a5c03279b0903391e01a30d42799890331a463030c6461a116006286724c03481948c3202662040 10 1023 4 15 11 2047 19 524287
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00721b7091698a0430a1810c08604301f0aec3740b809b82dc06623301806bc11b10d0060224312009003061410808304084001 0x1a3e01a3d9f13d9e1356712d7e1256723e7c2320192e0192d00b4f01b4b01b4700b4300a4f01a4b01a4700a43b823fb723bb3237ae2330094f0194b0194700943ad13fab13ba6137a5133a312fa212ba1127a01230084f0184b01847008430183f9d03e0183b018370183301832018279c026018250181f0181b0181701813018288f0249845800c509714c961409504c9004c8d0240182017024050240801471234902406723c8f238811346724c8d2407914c0093c00b5e01b5a01b5600b529a34e9934a943469334201a3e01a3d9213d2c13911135911310085e0185a01856008528e04e0184a8c046018428b03e0183d8b02e0182a018290182801822018212601e0181a0401601812741307324089138881348625c852507223000b5c0195c7112070240811347112c 13 8191 6 63 11 2047 20 1048575
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0bc0380700d46f5db1b41680d01a02484809012024030c600c0142280500a014010c2004002304008000800 0xa5cc1254c0128bf1248d024bb14c6713c9513400a5e01a5a01a5600a52c424ec324ac2246be24201a3e01a3d1612dbd129bc1252a121ba04e018420183a018398b036018318b026018259c0249f04c6703c018305f024b645800c50b2230b514cb41407e04c018409e03cb234400a5cb1254b0128af1246a02401818ac014aa45800c50a924ca8240a704c0184000a5ca42543402439014 11 2047 5 31 11 2047 20 1048575
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0050027833c09e04f027812859404a025011458a045022810838404009e08f007803a09c82e405e506a41860810010000000000 0xdd014db45800c50da24cd9240d804c00a5cd5254c803401828d4024d1348d0340c702401818ce01401a3e01a3d6712d7e1250094cca0140094c6723e7c2320094e00942cb13ec91320192e0192dc801dc701500b4f01b4b01b4700b4300a4f01a4b01a4700a43ed23feb23be6237df2330094f0194b0194700943de13fdc13bd7137d6133d312fd212bcf127cd1230084f0184b01847008430183fcc03e0183d0182f0182b0182a01827c6026018230181f0181b0181701813bb04c6703c018308f0249504c01840 13 8191 6 63 11 2047 20 1048575
def cc_36_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60e3031818c0be25f02f817c0be05d09a52c435e12f01780b812eb940ca004c124092008824401630b005802421200900402008 0x14826002571fa2a8fc13c7d89a3dc0f1ec06800b4f959a5ca8d1c0168600a4f94925ca091c0148601a3f00d1f0068f40129f2514b920a380250e4627f2213b8f09bc684ce3225e7d12d8c095c5c49e2824b1012300427c3412e1808e008438581fc280ee0c06f0503381817c000adfe04efe0237d00fbe406df002ef50133381e0060c0f20480182846812002930018bc01c5a00e2b0031480369c01b4d79926b0c9252848af2241788a68c05243428af01417782700613598098ef03e00c1c8060c8030620182a4601319c0f003060cb02476012394901c8460ea4580062838c8c1d2298e814073826394d21c8260ca024719a2002971c44a8e1128700923240d0030507c024 13 8191 6 63 11 2047 21 2097151
def cc_36_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ece2713883bc9d2e1703816cb0582c10c80401acd06830980c0601e8e06214080240200 0x90a2c003141d84992004c8f8204548d0012b91d1543389e0064d2380311b014481261fc4d0fc2687f12c00d1c8068c4fe27c6713d8b097454488012b9131545d8a619c4f22403111014004ae43c0f21c068d803484a2c003141ba4990814c838a04080a0014b904254071264040e2044890113c 9 511 3 7 11 2047 21 2097151
def cc_36_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc806402f8b7c0b625a06d01641b00d706b815c0a623381884b835812b044c424010087043021800c004082000430008000000000 0x55c9f9549f12c00c189e8140065c9da5400c280b82400534005240401400c1c7b83e9983200c2a00c26aab4eaa342a924ea8a429ca3d9ba3aa7a36a6a350055ea495aa415600552a394ea294aa01469e1429d13e9c93d9c12e9b92d7a84e668425003a198361501d9b01a00c1900c189a8169a0159901400c1100c28478244a84c00c484082405824068140d84c0075e00f5a00f560075200f4e00f4d4d23d9823997a355f2311013d9713996935171310045e00c5a00c560045200c4a00c497784600c4200c4100c407783600c355d02e00c2a4702600c221401e00c1a0501600c1200e5c00e4c006409393c9313400e3833a308b13473934 13 8191 6 63 10 1023 20 1048575
def cc_36_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0360663cc188b00e00538a0130a60482885101e23c0704e01c0380510a0102200308600c018030003000 0x2bc8b15d240ae0a0568550012780093c005af5b8d6ada6ac00b52b61a75a8d2aca68d64342ac11f4e08f6c62b561156af8a556c51ab227d3a13dac8975604a69e2454d1217c02733c10aae07a018390881a8060c54205436026a189a54c4d2842495013c1a8125384f2982994b14400c0c528051ee0780183000c0c518052888b000c50a19205085028209801840 11 2047 5 31 11 2047 21 2097151
def cc_36_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03e03a1740e43c8390685d0188f10620bc57811f2203c4780f01e0306600c0180300318410610c008810001 0x14e13400c0c5f40527c2700095cbc8aa5084b00303178014b41265d813003080018180400a624d3b0e6858625ac292b61092b0248d7f23ebf11ed608d66e4640095ebe0ad5ec558012a57a14ebb8a55d451ae828573136ac09adc84ba6e25af904e690212880e86e06c2c01d00c0cdc40540302201828b7812344100030516b024b4a2c003142d04996714cb3026006102ba248d0040005ae002942c42a16013c 11 2047 5 31 11 2047 21 2097151
def cc_36_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0470210b0807e1bf01f80e857403809c00d826c0330d980cc0601b001800b0415109044802010c106002821400a0020c100002 0x29733c4a94323c00c14674092ce2999b04c00c20002973324a95d12400c146600932c2a967134ca12a580490034b9922540b8126405731e2a80192c7e09f6304c803254019260052f694974014b9a325ad112b684957404a800a52cf92767092b3448d97242b911f4e48f72a29d93142bf89d5f84e6b226d39131ac8935cc495f409cd30425181d0e00d82c05b9102a00c148060a31c04d8d025c5812006086d0269882340052e0024927c24983458c112054c533004a950124 13 8191 6 63 11 2047 21 2097151
def cc_36_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc069161cd04282041020810407c1be01e82f407a03d01c88e407203805c00d436613109802c0028e110c8803831c00a10110002 0x3808b001c50df9266f89003609800c5ef2a2d791167c68b1df45600629775144018a1c934ed49a6f6893bb249bd624cce124d94917a6485d1241e692072853b5c29bca13ee489ced84cb682638112aad89371013b8609bc104c00c248681177a0840184100c204180f9ae064a602a2501300257001249b9458dc1206dc5336a299b313cd909a00606362028009442401a0060a35804942130230120060601a02800924dd92d6e895b5a49ba824adb1236d09172647d51232004af6c056b5e2ac00952d70a76b45375627d7413ad509b4f04cb5225da812d828273581094a074450361700e8060674e02a018119d92a0060a3200493b25400c14690090014b95a124c901463c0932c27d94132c0095568499fa07cd5032520150e8099f807801830 13 8191 6 63 11 2047 21 2097151
def cc_36_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd02f5bc2f0a96649826089220881c67015754150540d8340d028c912409024090114401000400000 0xef1ae76c973a84a1c705c00c28771163b68a14324ce30266fc1009c07801830548141300921007cda032ec01775c08baa8b1d4450b412672c5338a099be040c109c5704d2ba248a80382581a0060a3a4049cb13edc0996084aba024d0703e6c81973c0ab9c04dcc4580052672c50001299c8458e3a28006d338c299c514000d1c8068c49c27bc2135 10 1023 4 15 11 2047 21 2097151
def cc_36_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd22d20ce2cc1ca1c81c8091c8e18c18c08828807c67c07c07256e26e06c16a16a06a062427e2601a60a80a00a00a0005 0x1ff05c006140018287f40916714c002d4000a5c002d7a0035a7f8d5800b527b0d39ad34d5b08f5fc2397ec8d5972317e8569f91567d8529f5149728519ad1417284d9f11356544b95212242c138de0420800f4018397e00d4018312b40a8540266dc4d1b5144006061f401477916000c505a09314324006c13001840002971f02544f84a0018287bc090018381440d00d0140060700183e0060c9e802a144099f624e7d4935c92456a09098423a57c8d80095e7cc569f2156002549f1146724515ee13e5dc4e9ed1365144c9ec12e6a04b50a04e370108ab03a1400d83001d7ac06801819006061ea0167a4055e701400604400b5c770971d5250730571c805c700141cc14e6e45098312a5784990904e36c108aa02a13c099de45c788971e125078017001850 12 4095 5 31 11 2047 22 4194303
def cc_36_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1027059c0260470a1bc16d09b016a09a026801a00680188662017845c096825a016805220a692900983260094125008051e0801e0000000 0x22115c8805500192c87c0621e01419c4f87c1320064a801926910d6a433568c8d363034a8fcd1a3d34500297a3c25d0029723725a8d895a352558d095000a528cc93a3224d8c48fa3023d61c4e55413165c4b62d12a8b04a62b1288a049a271258984913c121468138df0422b80e85c0362f80b62202a0060a40182887409a1c02586c090018210060c2192447785100184885c9713b15c43c0f0018307791621424c84c90000940848130018404ec950009280060a2100240060e0590340029700181c08c1240084143c0fa0c03282c0a8590260060640081186116400c51002d761635500297800a5d00297202255002949fa24e6ec9098623a58c8d8009568085561514e7cc52a111466c050a0f13e5f04ea0e1365244c80092e0024b4018590021450d04e0061080183a1600d8018290060840181d006068018190060620d0160060560a014006044009440061220804415c09162134002490560340060a2040240029700095c80917800c5d81cd760035977cd5606351814975a32595b4956032510025780095d00253a02149002508009417e44f9ba1326144a96112600617401859006154018514300f8018320060a85502600606401811 14 16383 6 63 11 2047 22 4194303
def cc_36_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd868afb78bc5e2f155a84b618fa78b89b2d86c2d5609448240da5a170a05028028000000 0x23e498590388ed2a45e4a22a24800c28884124769523a2511c9240061447009000cb9171288a49244a0a2200488e83e388191620a86004c3383c0061800191001850478240031a45e9722e4a8ae9248901443e0911c07c708322c0150bc09a2a2b9149544f8964460621e028a1a306209c3104a5d02428d83e3801915e0a85d04c00e5c8952a4484a22324846824 9 511 3 7 10 1023 21 2097151
def cc_36_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60500e7833c09e04a165011848c0460200d0008003a19d00e807403a01a8ad406223101880c4058288903821810a08500202004 0x25e458002932521400029325b4589691414234c938132480404800b8e90222d406864016959162554509489316714c934132470409488fa4023247c0f8e80322d00a8620269411624f450006d324e04c93410001a390068c46713d1f84d6494580071424814c91c5009504c00317a6745a9991666545898515800c5297d14400c50970d3a3134d97493a3324d9748fa5c2398fc8ca3d23196453a5814d95c531771495945165414294c5065114093013a4b04d9281300184925011646042006104018404780f8e60322cc0a8610260028d000a4c394100e40309091624124c900500e3030 13 8191 6 63 11 2047 22 4194303
def cc_36_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0740ba01d00de2ec0f583a0391047063031808814401f0ce067003801b82d816c03210b385802030a185002801400514280005 0x60627e0149f0d6000b505a08f27b03c0060c06c24c0068f11612419c0f09f04c19c0f0cb024002d7a8335aa04d5800b529bcd3a3234da0096a7f2569d492a7424997491a322419748da702355b04f67d1399e84d5741316244a55512148c138ed0429e40f89a03d1f40f0018399e00d6770320060c4018302e00a86b0269048d23e2440060a27302498116000c5059c53142140254130018400029723b2544f84a15d1240060a08d02423c0900192c0064f8019320064a8019269d4d3a7434d970d163034200297a7225a9c495800a529c091a5c2459bc8fa3023d6704b66e1299b449545121488138eb0422dc0e86903630c0b66c02a0060a4018289ac09a6a0259a409001821002d725e25c96c572561509401724905097893a42242484138ea0422d80a8680269811726415c98c5426205c0061426035c9685725515093c17001850 13 8191 6 63 11 2047 22 4194303
def cc_36_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03d83ec0ee2597ac03582ac05602b01406a0050027833c09622b81580a034e0a60528294042221001bc0c00600108080001 0x717001a490029048614da6c516a445e00317400b5e002d7400b4ea90d2400b42002d06a325d9c896661255a7c94400a4da249169e15d7cc565df155a745469c05e0061769a05c00616401855006148018510061412a03e0060c80182a21009a6024449c0f00183098116000a40a5853295140a50130018400064b12713ea3c4c80192a00249a9845900314400b5e002d7688355002d4a8034e910d0800a56a209569724e9c892a932468dc90800a3e0028f5a312da484a6911255244852504e0061080183a1b80d80182d0060a8018290060a2900260060968e02400608400a440061228c0448ecd523b4500029713b45485c52001858a1c1528845e0031768b35da0cd6661355a28d4400b4da24d1400a5e00297400a4ea2092400a420029067f23e90c8ca8615d5f05656d155a14546161490025040185d006164018550061452403e0060c80182a1b409a8205c00614000a5c 13 8191 6 63 11 2047 22 4194303
def cc_36_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x5a0a8740a80500908470708a214028050005 0x890340060a2ab024980d6088024778d6219158a9c0f00183000317800c5da9115400c52002d5aa4355002d3800b4da6096400a51a0c8f6aa239aa48d637231860564009518004f6a8139a984d5b01314ac138018420060f4018390060d4018310060a887026002d708605c0061423b254a884a2a11240060a2a0024 11 2047 5 31 11 2047 22 4194303
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_21 (Nat.sub p 672)) (cc_36_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_36_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_36_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_36_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_36_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_36_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_36_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_36_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_36_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_36_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_36_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_36_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_36_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_36_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_36_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0xaac1254c8e6a646b53139a9c1e54c4d4016974d349a692ed404a2a024950024a6928d345769a2a34d05ea6ca2d341700168f47459a3927528532942814a04ca392351c4a68e24b47026a3c9951c0900149746044a15aed0ad468568b42a49a1c2a50a576852a200a479ddad504172776ad3ba5a9dd2b4fc052772733db589ec1e4ee4d67707d3b8359dc190028fe6969d34b4d9cc124d296a694ad34a469a51f4d24a66924b3482a9a4134d20966904800a3b91a2d48d166468b13115c988a84c4172468ad3035c91a28cbd1624647d2323996a2c4b51424629d2314d918a64ab162558a123142918a0ca48fa4628126c589362849a1324d0812304e91826c8c132478b12394c91ca048c1080146f0db5a86dab481162404992014086da347c9321b68b0da5d8e12a4704a2382491c02486d2d43695a1b4ab0da5486d274369361b47d0da3d8b92e45c9521b2550d92986c94452572292a90d92686c92c36492234a91192888c924360aa1e2b90f1548780c43c0521b04d0d82586c120028ce194890545985d2e414d560a29d0924c849204241320a28d080248289f4144da0a02d0583282c154140500129704044809aec04d46024bb0202480928c045240128efc35a7fc2e3f0d59fd048fc2397e11abf0569f82acfc0350049fbce939e749afa01479cad3ce559e728cf7a547bc123ce4f9e726cf392e79c0d3ce059e702af402a79c0a0024edbd8b4dec596f62c3c0971e04a0f005c6f62b3bcd71bd8a2edc5876e2837a939bd49aeb82e75c1137a931d48b0ea4506f5213a4091bd482e71267381539c099bd480e5c5872ca037a4f9bd272e2c587162838a531c5280de84e6f426b844d5bd098df4586f92637c901bd0840093769d2d34e959b78b0dba406dca634e919b5298d3a456c49e3624d1b1028d395a69cab34e539a729ad602469c9f34e4d9a725cd392d69c0a8024cd8b4bad202462d2d3169598b4aac5a5462d2733a9519d048c5a4a66c26316919984a8cc02462d2132c5518b29cca25462ca13249518b054c795c63caa3160998b04ac613262c120024bd7169cc42345c5a12e2969714acb8a4a60a2c3049017148cc02545c51f2e28f57d028b895a5c4ab2e2539782a8bc0145c4a52ec1317128cb89425c49b2e24b97102a0092b5bc122aed69576acabb4e5ac122aed29668b0b324c598a62cc1315768cabb4255cad2c4541572acb013c55ca52b91615c480ae14055ca32b45515725cab92955c1e80249d3269c9934254c9a26493932484a813c4c91b29c4f13246aa514c528a2294051322b4991564c8a728c05132294a0c585052028250141098991464f4aa27a4b13d028991424ed2a2644f93227a9912e4c896a640693202c990154cc192640500124696a394b51aa5a4e52d26a0083f3d5a59ead1cf54967aa474989e24c4d0f52967a9473d49f9ea4ed1f8b08f84c47c201ea4dd1b2a88d81846c0a1ea4ccf525e7a92b3d493a2a4b9152447a925444aa222061110287a9234381e21c0d0f50967a8473d41f9ea0ed078b08394c41ca01ea0dcf5066822543d417a04911012787a82b3d4139ea08cfb2a87d93c3ec9a1ea07cf50367a8173d81e1ec0d0f50260083e3bd269de904ef29a779413bc1f0020dcc647e760243191d9cf160e72987394039c2618c8dce469072130381a21c0950e0250701243191998c4fcdd0286313b3622c1b0930d84806c04c3189b98c4ccd44a86a0243189798c4acd0690683403189399c050c62466303e31c9f194050c72646381d31c0a98c098010645d24e2e925174918bf4a85f9282fc92174908ba2525d1252eca61741380105e4e23f2711d969160b42985a1402711b95ed10af4a8579282bc921388cc9c27e560142709d94f160a749853a4029c261384dc9c26652254270979384ac9c24e4e1232789e93c4d49c07c4e02600415116d388b6944ac58254a612a5009509845b4622da11164f48b26247a4023d1c1161388d4804584622c1700209c88270441340cda590a970854a019b470cd2586691c8126819a3f1f8930fc4943347c3e13c0cd1d8ef160772983b84c1dc200668dc334663a2341c1a50e0d18714683813d0cd1906652c3328e362400cc9f8d44f03327631458189260ccd20624603104c18d180c41003326e2e9541749e0ba0605d028199331641e0b48c0590681984b158ae0ac5403308e1983f145a00a20f0510681983b12e2c0969304b4802594c12ca00660dc466802302c11c9808c090330661982f0cc15880d6040690203400cc1387a9203d4601e1340cc11872550392781981f0cc0d86605c342481a03c0cc098020982629c1314a098a304c5082627c1313a0989b04c4c8290981304e09c1204c0d80103e0125908c0b004960216a80124e009250371601b4980da4006c26004918024840ba5405c120048f80247409358049a4024d000246c0123202cac0165000b2700614802c1c004138052b0029300149400c520050600103600d2c0040780102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 684 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 224 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_7 : treeBlockF 224 256 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_8 : treeBlockF 256 288 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_9 : treeBlockF 288 320 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_10 : treeBlockF 320 352 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_11 : treeBlockF 352 384 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_12 : treeBlockF 384 416 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_13 : treeBlockF 416 448 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_14 : treeBlockF 448 480 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_15 : treeBlockF 480 512 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_16 : treeBlockF 512 544 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_17 : treeBlockF 544 576 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_18 : treeBlockF 576 608 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_19 : treeBlockF 608 640 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_20 : treeBlockF 640 672 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_21 : treeBlockF 672 684 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nj_36_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_6 (fun _ h1 h2 => treeBlockF_at nb_36_7 h1 h2)
theorem nj_36_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_7 (fun _ h1 h2 => treeBlockF_at nb_36_8 h1 h2)
theorem nj_36_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_8 (fun _ h1 h2 => treeBlockF_at nb_36_9 h1 h2)
theorem nj_36_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_9 (fun _ h1 h2 => treeBlockF_at nb_36_10 h1 h2)
theorem nj_36_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_10 (fun _ h1 h2 => treeBlockF_at nb_36_11 h1 h2)
theorem nj_36_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_11 (fun _ h1 h2 => treeBlockF_at nb_36_12 h1 h2)
theorem nj_36_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_12 (fun _ h1 h2 => treeBlockF_at nb_36_13 h1 h2)
theorem nj_36_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_13 (fun _ h1 h2 => treeBlockF_at nb_36_14 h1 h2)
theorem nj_36_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_14 (fun _ h1 h2 => treeBlockF_at nb_36_15 h1 h2)
theorem nj_36_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_15 (fun _ h1 h2 => treeBlockF_at nb_36_16 h1 h2)
theorem nj_36_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_16 (fun _ h1 h2 => treeBlockF_at nb_36_17 h1 h2)
theorem nj_36_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_17 (fun _ h1 h2 => treeBlockF_at nb_36_18 h1 h2)
theorem nj_36_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_18 (fun _ h1 h2 => treeBlockF_at nb_36_19 h1 h2)
theorem nj_36_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_19 (fun _ h1 h2 => treeBlockF_at nb_36_20 h1 h2)
theorem nj_36_21 : ∀ i, 0 ≤ i → i < 684 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_20 (fun _ h1 h2 => treeBlockF_at nb_36_21 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 684 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 684 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_21
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xaa55aa55aa55aa55
def s_37 : List Nat := [0x55005500550055, 0x2211221122112211, 0xa050a050a050a05, 0xaa550000aa55, 0xaa55aa55]
def g_37 : Nat := 0x15005500150a55
def ep_37 : Nat := 0xa000000004000000a4000000000000000000004000000040a0000100000001000000000000000000000
theorem epk_37 : ep_37 = edgePack 0xaa55aa55aa55aa55 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_37 : KnownBin bds_37 := by intro b hb; simp [bds_37] at hb
theorem sub_37 : ∀ b ∈ bds_37, 0xaa55aa55aa55aa55 &&& b.1 = b.1 := by intro b hb; simp [bds_37] at hb
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_37] at hb
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8606e370b85c2a550a0cc66121904462110883c9e0e1703443801 0xb1445030924489247b441010602853443a303020203c1144ab4da3459a498241714d6945583e4832402a2826181e0812001f 9 511 4 15 10 1023 16 65535
def f_37 : Nat → Nat × Nat := unpackForestF 0x165103a687450c93191229206417e8815342a2b028087cad10219042a34606080213103c083c2510209001f 5 10
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 23 bds_37 (dagTraceF m_37 s_37 5 f_37) (cur_37 0) s_37 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37 : treeBlockF 0 23 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 23 (dagTraceF m_37 s_37 5 f_37) cur_37) = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 23 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 23 (dagTraceF m_37 s_37 5 f_37) cur_37) i = true := fun _ h1 h2 => treeBlockF_at nb_37 h1 h2
theorem lb_37 : LowerBin m_37 s_37 g_37 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xaaaa5555aaaa5555
def s_38 : List Nat := [0x555500005555, 0x2222111122221111, 0xa0a05050a0a0505, 0xaa005500aa0055, 0xaaaa5555]
def g_38 : Nat := 0x21555000a1555
def ep_38 : Nat := 0x80000000000000000000000020040000a004000020400000a040000021000000010000000000000000000
theorem epk_38 : ep_38 = edgePack 0xaaaa5555aaaa5555 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_38 : KnownBin bds_38 := by intro b hb; simp [bds_38] at hb
theorem sub_38 : ∀ b ∈ bds_38, 0xaaaa5555aaaa5555 &&& b.1 = b.1 := by intro b hb; simp [bds_38] at hb
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_38] at hb
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e1ce066833409a04d02681340980cc026012c1960402df82fc07e03f01e84f407a03c05e00f00760bb01990cc0640b1040e0001 0x14921005c1f0a8061100c220b844140883a13470250d8461a08a32110601f0b0321505c26088480b02815050301c90034a005044070881e52830a30593e09264104b818910281e0203a06110080e6634fcb69790d1f15a1e024fbf4977891ee521da23faf477568dea519d314fa32974451e6ca1cd13f962771e4de2099c392f83256f849dd491ba04f73096dc129b423ae0465a086b20fd441f2783b4e06e960cd00191f82f3605c680accc1398023220444207c780d8881a1002e0805804098001f 13 8191 6 63 10 1023 19 524287
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x84201802007c5f07c1e15a151505314c13040cf13c0e1380e0380e0380e0308c0300c006c0100000 0x1f13ced2270923d295e146e89f724cb525d212d200eee056e089a81c941e484f320b98854b8225c11280893814bc26da12ac08d5845a822520fa6065282e9016a606a302c9014 10 1023 4 15 10 1023 17 131071
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42f287a10805f17c1e1781e0745d0705484c52144510440e3344d0304c0300c0300c0300c006c01 0x2f834bc093634eb6d36ba49d69074a3dce8d5e949cc507213dc44d7084d181170039ba0c6d81c86102c128aa5129b48ae92ab246a08fa1a3da84a5c921160b6902592112801c88132194c9a172605492112484494136404a8e11a30458a112203e860f6102e4c088b01a820592030 10 1023 4 15 10 1023 18 262143
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c230759d0741d0741d074176585515415054150360c1300a2280912407214850104400881100400 0x104d6205a8403487f680fc0f1f4183d95c7a2a8f2531e0a23b81876028e4111b0aa390466c08ae20f920193802e2d04438069bc0b360486868892911a89a24b4068460c6910b8a232a342e680c64c00da20184c 10 1023 4 15 10 1023 19 524287
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe9e8e8b7a2a099988a8888888888885e5858585858582e1a1811100200000000 0x5e044a114ca01449f13c9e1345d0549d0189c0140b03c1603099044980189701495458944509324c922409104c900408e15c8d1548c13c8b1348a018890140802c13020860448501884014 8 255 3 7 11 2047 20 1048575
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0e9d3d0d0c2c0c0c0c0a4a0a0a0a08480807963604b48483a31301b0a080100 0xb8225f05cbd0a0c4112ec145d024b86b96ed52d81c5a834b34b964952c41458024ad089548c2b82656040aa688720b0981054048a708806111802a52818a402838160302a2f844 8 255 3 7 10 1023 19 524287
def cc_38_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a9a8a88572706953505042403938381502 0x1a82268248cf488d215338246684457078900c124226505cc90a0ce1131c1c630346506988d230da232054c209182110f41616820 8 255 3 7 10 1023 19 524287
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_6 (Nat.sub p 192)) (cc_38_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0x66a48cd4899a123342200b4f0169792173242800b47c60718c0d005a1e0b48c168982123042200a4f014977a172f42800a47ba051740900521dab5cb56a96a0e2d41a00a3fb04b960952c014580240147758132b422560400146f54d100519d3848a70880253e900c52014012960251e70a64e1449c279384d2700c4e01401286024fe64224b81897028024ee422c4845090499209024026480400126f1257224aa4493c8926912062240a009330125f0c112100c4201401256fad61f5a83eb487d680fa0f1f41800927762b8ec551d8a63b14476030ec05004918084f01096de119bc1f3782e6f02c021280423aeb4e5d482d44d1751eb42305d46aba505951a2e93d63260ba4d57426ae8395e068bc0917418808465b0380210c041fac12852494a491954a22912953690a4094041f2801c01076020dd302e26054010668213524222084a4108c8211504222083e4107a820b9040b008320105e7c4f0dca51b9463b4886e4f8dc991c2483702a020b8d40e0082b0104e62170c42a008232309a5c1108c25118462308a461108c1f1384427028460c88c171182d2302c02088040f8f85c1f0a80206c48268904a1208c2411448220903e17088240c848170a0441204424058040d00817052941a90034a0029460527c1411014990292e070880a488140f00816030880407004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 209 bds_38 (dagTraceF m_38 s_38 6 f_38) (cur_38 0) s_38 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 192 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_6 : treeBlockF 192 209 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nj_38_6 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_5 (fun _ h1 h2 => treeBlockF_at nb_38_6 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 209 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := nj_38_6
theorem lb_38 : LowerBin m_38 s_38 g_38 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xc3c3c3c3c3c3c3c3
def s_39 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_39 : Nat := 0x103014301030343
def ep_39 : Nat := 0x20000000040000002400002004200020040000000000000000000000000000000000100014001000040
theorem epk_39 : ep_39 = edgePack 0xc3c3c3c3c3c3c3c3 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_39 : KnownBin bds_39 := by intro b hb; simp [bds_39] at hb
theorem sub_39 : ∀ b ∈ bds_39, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp [bds_39] at hb
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_39] at hb
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40d1068814019c14d066813409614b0250320290047063811c08a14502203100880420a1010418204101f84fc07e031380e0001 0x60b008960e1380f08820050340a0c340172602a53014120301412048201003c18068280b08814090202203020050203653868a10c93a1626c284b84c910884a0e08c180f824190382a0404c06078080ee6b4fcc6978ad1ef9a1dca4fb44976691eb921d6a3fa9477448de6d19cb14f952972451e3ca1c613f89277044de0499be12f7b256f049dd491ba04f73096d8129a423b08465f086b80fd4c1f2883b5006e9e0cd18192282f44056760a8e01395826290465007c840f0f81b1e02e3a04c04090001f 13 8191 6 63 10 1023 19 524287
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4281a02088020074dd0741d06c9b0685a06819164190640eb380d1304b12c0b0284912401804001 0x30208612a08467e0f9f0327a0998025780783812744f1c930600a1b2406a10198280c0b1ba4a68919923e628c9812e544b5782e460a570225a085602054070102020070681c0c071384a4c119283e480c9182a44099001e04075001c 10 1023 4 15 10 1023 18 262143
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x882207cdf0785e0781e0781e07452b48111404f13c0f0384d1340d0304c012031084200801104001 0xbc4e2e93494102d8281a4f2d24ab291a923e948f5912db0496b82aac0a6a828a80992021a4072584c9453268401a0a248209c12a6046960fa503d7c0aa40268e07848127a0918134841020028 10 1023 4 15 10 1023 18 262143
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0956328c23084a10805d3705b1685a0645906058042100400d3340d0340c1300c03001b04001 0x2012e3fa547e050fa09050081181c07020f40f1e4180301013040ee061d80a39044682a820101c414378207208cd0115c01f2703243054dc099b40f088126b2b8d4541a0240824c6869cc0d356924b3a416629a6851594271384964084c610588203001c 10 1023 4 15 10 1023 19 524287
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c261067cbe1f0f86ab0980c0592c152934824104803c98cc0592c144a0500f8280200 0xa125ca02549f1289e1249d0289c0241c0109a2489924498048970441b0102701c110109405c93050100101a02091018900148e0388d0340d010190208b0188a014180101701088458874508624c852408404c83040160102401c0901015010 9 511 3 7 11 2047 20 1048575
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6d0d0d0d0b4b0b0b0b0947b787878715b4a4848413230303030303006000000 0xc4238c3234c2138c1134c0038bf034bd148bc144bb048ba044b8128b7124b6028b5024b22404305834054b0010b2354b1028af0243203c3e030ab010ac028aa024a8458a7450a614ca5140a404ca3040 8 255 3 7 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x2c58a30993060c183060180000000000 0x19e0c34024670445a0789c0c32d2e65250c92b9905431c2e63050 7 127 3 7 10 1023 19 524287
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_6 (Nat.sub p 192)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0x67048cf0619c11005a780b4bc64b98c94318ae63150c60b98c14005a3dfa38bf4697e4e2fc9a5f838bf06802d0ee8a45d144ba091741100527da928b52496a0a2d41200a4b0148f5ed52bc1458010af0480290c051fd5028ab02154090051dd1c58a38a1465328ca05184ca3080028de712e4e2549c2513849270144e024014672e9225d224b848970880253c04a5c985c930a00251e400c48014012871a0e2341a0093f8a03114050049dc1c58838a1069320d204184c83080024dc0499bea5c7d4a8fa0a1f4120092f01256f20f1e4180092776030ec05004918084f01096da119c4143683e6f040da099b40f0084a6a2b8d45400423b134e62482c453588273104262082c410004233001c01086ba4e1749a0083f5b050a892951232a12554054a80a550142a0260107ca4070041d80837010668e1293420238464707c8e0f52410238264703c020c804178082b3c09484100f023200283c07c780c8f0131e01e01054724f0e498008272c4946a900d4201624633050588f8b1191612e2c05c58088b010960200104c5407004118081f2209444118881f110322205444098040f1001c010360205c04098e1380229c04508089d0bb4017260044d854a60112e02244240900825078400f0600411834140103e0a08814090081904044020540a0801408010260203c0407404090001f 8 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 209 bds_39 (dagTraceF m_39 s_39 6 f_39) (cur_39 0) s_39 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 209 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 209 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := nj_39_6
theorem lb_39 : LowerBin m_39 s_39 g_39 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xff00ffff00ff00
def s_40 : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def g_40 : Nat := 0x17005f15001f00
def ep_40 : Nat := 0x4800000a0000000000000000000006000a04000e0000120000100010000014005015001000
theorem epk_40 : ep_40 = edgePack 0xff00ffff00ff00 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 5, g_23), (m_8, s_8, 4, g_8), (m_5, s_5, 4, g_5)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_23
  · exact lb_8
  · exact lb_5
theorem sub_40 : ∀ b ∈ bds_40, 0xff00ffff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xab02ac0a80e39a8e023808b0e2817069c007001c006d0db406d01a05670535a4d013404d013404d01205480114345011014304a5a01a0001 0x1d15c019500805c00c5e00c5d02b4d02b4902b4502b410c24d1e2491c2450f2410194d0194901945019410085a00859170560085117046008450283e008320e02e008220081a0181602a4c192440402400b5c00c5e00c5d02b5d02b5902b5502b511a25d1425907255182510195d0195901955019511705e0085d1704e0084900842008410083a028360082a030260181e008121335c02b500805c02a4c11244019281012404024081441525e1425a122560f25202a4e02a4a02a4602a4200a3e00a3d0192d0192901925019210e05e008520084a028460083a00839020360083102026008250181e008120a35c02b500915c019500805c019280612404024042500093c0c35e0b35a073560535202b4e02b4a02b4602b4200a3e00a3d0193d0193901935019310085a030560284e008420203e0083d0202e0082900822008210081a01816de34f02b4bd634702b43d124fc824baf2478c24302a3f7d23b6b23702a336314f0194b59147019430293f0193b44137019333412f0192b1f127019231b04f0084b16047008430283f0083b02837008330d02f0082b01027008230181f0081b01817008130001f 14 16383 6 63 11 2047 20 1048575
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0aa0a05a009c29c09c098298094261a6005c25c05c05c05c05255015005005005004844804424023c23c03c034401a 0x2a4c7c4889849004143d02401050ec09178a23804405298d8132192f4225a7e4acf094815273a24a7248c0a9080d1f01a3d6e2bc065480ca53514603274064e5209b019314824c064940c16808290304a020840c0e8181501090cc11181ae02b505e2b8b8170042826124548b0a51414026008404c4a0880b0049e2103c01478840f00c25220464203c0604991af3135a5a6acb0d4815a72b34a4e68c0ad080d1f01a3d032b494559209f0193d4825c064a40c91019214607c060f5001e008390306a060c8041880830 12 4095 5 31 11 2047 19 524287
def cc_40_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd236903403a00cc14a725012028e0c7023811c08624109f84f817813c01c86e406c1b505a80d406a029302c81400a00500280005 0x69501526602444c248020a2f81201c50016b96c0d00e2f01c5dc46ba0ad6691aa82b51c24bb08965692ade251ba49b70916d0af0195db429c065240ca10194103275284d80c9525126030ba021640c2a808510303a060540424580440368954972a1285305c010a12c550149a01b48900780a4d269a201a4403681348c2381e02b5096681180f005a64824e05484028e80d1b0292d8e24a0612a30230083a0506cd80780c095745eac8b54915a8a295035e056a406d380da6cf24d744929c916712082a3d9846a0656a50ab0294e0329a0a4f80c9c8193203262d44b80c914904e0309b14130042481845030840210404200083901062020640408c135c056a0bc572002e00850 13 8191 6 63 11 2047 19 524287
def cc_40_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc4a5ca40a40a40a40a409a59a09a08e68e08e08a28a08818808428404dc4c04a148146144140238401c000000000000 0x7f34e02b4202a3d6e2358b45e02c528a35a8935602b4e02b4d6d34502b428825e8625a852568225202a466d24502a3e02a3d3a12d0192981125019210282d0282a008290082880026028257e024008217a35c7915c019507805c008507334402a3401938761340083875034733507205c02b5000a4c6e0247c45e7b45a774567445202b5a713566d34e02b4d7025a6f25602a4e02a4d02a3e6d23902a3202a316c14d0194927145019410293d4c1350284d0084902845008410283d0283501c540195001a5c2f15c00b4c5b0340184a5b0463801e0181201c5e01c5d5734d02b496a34502b416925d682553224d67249662453c2410195a019595a156019515a146019453712e019220184d0184a008490084865046018456404400841 12 4095 5 31 11 2047 20 1048575
def cc_40_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x822c102080ec67603b01d80e427203901a0ad006803401a00bc55e02f007c03421808b0450228010107043801c00428200004000 0x281264fa4426248030a244124c95c9d2993851006964a818900293293661228164c96488034a254920202493299245100296488189002952d7685ad56b56ab6ab5497aa52e8164ea849a05932092553a46a648b489100b2151a3ea147a784b6789500d2901a513649a6892cb92401a421e0b6501500429008511e09a3812c682400842f4911fc120163402ea0059200214438247a6b8e69100694421240085106091b8a20052c 13 8191 6 63 10 1023 19 524287
def cc_40_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9004802401200862c3021810c08603e15f00f807c03e01c8a5642a013089804422200f0850a28008304001040800400008000000 0xbc35cbb3502f15cb605c0185000c5cb925cb8250b705cb6050b235c02b50b115c019500805cc245ea345dc735ec635dc535c02b5977355c435202b5102b50c325eaa25dc324ec2249ad242ab2418923a6f236bf15ebe15dbd15c019592d155ba15201951019506814d5c145b505eb405db305c0085907055b00520085100850ae25ca5234ac25c9812400a549912473244a01289d124028289302402a4ca223c9f1289c1249602892024a224aa5246a224400a34 13 8191 6 63 11 2047 20 1048575
def cc_40_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5ae02e00de1de0da2da0d249fa9e09a29a09a06f66c16a15e65e05265204e24e02361851801800e50c10a10a00a0005 0x2c5e02c5d02b5a02b59dd35602b51dd34602b457c24de3249e0245822418b23902a315714d01949df145019410293d501350284d0084902845008410283d0283500b5cd805c7324400c5cd825cd823e02a320292d7212502c5e02c5ddd35e02b5ddd34e02b4902b4202b41dc25d8625977255db25102a3d71235da15d019595215501951d905e0285dd705c0085902855028520085100850d505c00850cc45ea945d7c34d02b49d434502b41d025acf259c3256a9251c3246ce2456915d5d1553214d01949d3145019410c04d00849d204500841ae244ac2547a35c02b502f15c019500805c0085002a4c7324401928261240082804024cb02c00820d035ecf35dc2355a13528a34a70346ce256c225502a4e8624acd24602a42cc23ea123d4212d01929ca125019211402d00829c90250082102b5cc115cbc150b905cb20507a35cc015cbb150b805c0285000b5c00a5c01c5cc125cc0250b705cb1050 12 4095 5 31 11 2047 20 1048575
def cc_40_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x28a28140 0x3d34ce229803503842600440 6 63 3 7 10 1023 19 524287
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_40_7 (Nat.sub p 224)) (cc_40_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_40_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_40_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_40_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_40_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_40_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0xdf493c253384266fa45df28a02d3f5da76ba5dd74a3ae5775c2f6c23ed70b802d1f542e69345d228ba41140527e4b5ec96bb9295b252364a3ecb05992497241280a4bb06bd60d76c1ae58352b049d60927012e60250b02bd60576c0ae5db5cbb6a16054ad92e5b250b60b96c142c02f5805db00b962d72c4ae580520148f5c97235ab5625c8d6ab1a97a352ec6a4d8d48d1a916952346a448d47d44912351ecfa4c9f4891a4aa70a64e1448d24d1a4966126cc2458d2492a91254924682a9029920512400c480148d04d1a096341200a437e8bcfcd69f9ab3f25e87048fc969f92b4192483048fc949f892bf0267f69cfc090051db645e6c8b4f0d71e0ae3c05c6c8acea4d1d41a36452726a0e4171b1ab3625a6c4acdc091b11cb614d0146ec8d15912eb225564492c89159023320440129eb4d75692eafa445f048b49456926ad2455b068b453804a3ac044458bc8b1694d2e29a50530b88b159162922b5e4549a8a905351822a354b6808a55914272324e4624a8c119142600937354bc6a96901ae2005c354ac7a910f4121aa523b0486a928d5231c044352bc6c130d4a30092f3308840d7881ad1735c2e2b85c17081ab103522069451160a2281404c2068c4c94080ab1012e2007c42118840f1003c0124e3892474ae0e2450109e2e97465220ba511709c0211c392f0725a136b81c9584122081240e4a41c17804178135e026b410d7020ae0405c026ac0c49009a902250020ac040b804138001f 8 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 228 bds_40 (dagTraceF m_40 s_40 7 f_40) (cur_40 0) s_40 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 64 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_2 : treeBlockF 64 96 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_3 : treeBlockF 96 128 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_4 : treeBlockF 128 160 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_5 : treeBlockF 160 192 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_6 : treeBlockF 192 224 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_7 : treeBlockF 224 228 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nj_40_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_1 (fun _ h1 h2 => treeBlockF_at nb_40_2 h1 h2)
theorem nj_40_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_2 (fun _ h1 h2 => treeBlockF_at nb_40_3 h1 h2)
theorem nj_40_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_3 (fun _ h1 h2 => treeBlockF_at nb_40_4 h1 h2)
theorem nj_40_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_4 (fun _ h1 h2 => treeBlockF_at nb_40_5 h1 h2)
theorem nj_40_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_5 (fun _ h1 h2 => treeBlockF_at nb_40_6 h1 h2)
theorem nj_40_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_6 (fun _ h1 h2 => treeBlockF_at nb_40_7 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 228 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := nj_40_7
theorem lb_40 : LowerBin m_40 s_40 g_40 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xffff00000000ffff
def s_41 : List Nat := [0x5555000000005555, 0x3333000000003333, 0xf0f000000000f0f, 0xff0000000000ff, 0xffff]
def g_41 : Nat := 0x1117000000001f5f
def ep_41 : Nat := 0x60000000000400006000000000e0a11120000000010001114000000001050
theorem epk_41 : ep_41 = edgePack 0xffff00000000ffff g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 5, g_25), (m_8, s_8, 4, g_8), (m_7, s_7, 4, g_7)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_25
  · exact lb_8
  · exact lb_7
theorem sub_41 : ∀ b ∈ bds_41, 0xffff00000000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a626809a025c39605f987e01e847a01e807905e407805d047401d006f1555a5501501540150050113c14e052c34b012814904a6001a0001 0xc5e00c5d0c34d203491f3450e34102a5d02a5502a4d02a4902a4502a410194d0194901945019410085a008591a056008511a046008450282e008221c138019340403400b5c00c5e00c5d1d35d15359083551b35102a5d02a5902a5502a5102a4d02a450195d0195901955019511a05e0085d1a04e0084900842008410083a030361445400b4402a3401934131401334000b50143400195c121501023802a340f13801934040341845e174521635e1535a113560e35200b4e00b4d02a4d02a4502a3d02a3902a3502a310194d019450193d0193901935019310084a008490204600841020360083500b4402a5c0a2500195c091500403400b4802a3401934008380435000a4c0c45e0b45a08456074520635e0535200b4e00b4d02a4d02a4902a4502a4102a3d02a350194d0194901945019410193d019350085a030560204e0084d0203e0083900832008310282e008220081a01816bc34fb434ba93478834302a4f8224b02a477d24302a3f7323b02a37642330194f5e14b01947571430193f4d13b01937361330192f0292b01927211231e04f0084b19047008430d03f0083b01037008330282f0082b02827008230181f0081b01817008130001f 14 16383 6 63 11 2047 20 1048575
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb02aa3aa0a81a80a61a609685fc5835615605605605415405214a44a04a04a042440140040040040040038401c000000 0x4923801403098e00b0040e3a14074680f0d39d9a10194e72284064f5c09d019360326b3117a5a2901a5e924a406935f12501a460348b2057a30ad44156802a4065380ca6bf13e052740a4d910990192e7c25a060740c0d0081901030f40580c0ab7014010220a8d170aa0292405248bc50179a03135c606a00a54170a02c14c5628802061500a029384a2b890550040c23014034bcd4949a12501a460347a0a8e80d1b01a35662bcc856968ab291525029c9c52930a3221420327c064f40c970292d01072020c40414808210303a020640c0a80811 12 4095 5 31 11 2047 19 524287
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xad8ac0a82a80a42a40a216bc6816426406025e15c15a15a05a023c2011a31811231201200e20e00a20a00a00a0005000 0x31a2ce2451034bc069740d2ad8252a6494069180cab01955c229d4452b00a346142be27c0a4e8149b321320325d604b40c0e808190302a02046512801944038a11450004925d459b88a206976c12d01a56034aa0693a492101a3e6a464065780caedb14e9e2956851a00a15913e052740a4d948990192eb025a060b40c128181d0103206054040881944a84b006912a2284212484291144b00dae5645eaa8a54c9680d2b01a4e0349a06915f12101a3e684654857a88ad501569e2a4065180ca2ce13e052740a4d938990192e7c25a060b40c128181d01032060540408bc014944a006511d80a3a014948a114491c80a008188e02806d4228a84313c05269084b0040c41014 12 4095 5 31 11 2047 19 524287
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb809148e18c18a18818808428218208205385204e24e04e04c14c04a14244204204203853613600b6081042021001000 0x2b5d7f35a02b5602b5502a5e02a5d8124e7524a802466724202a3e7f23d0192d7e12901925291210282d00829028250082102a4402b446a2346a248781280192402b5c7c45e7b4527a35a02b5602b4e02b4d02b45663427925e7725a762567525202a4602a4502a3e6623d0192d7412901925271210282d0082902825008216e25402a446d1406d34002b506e3400195c6c1506a23c6912801924008286802400a347245e7145202b4d6634a02b4602b457025e6f25a6b2566725202a4e02a4d02a3e6623d0192d6512901925221210282d008290282500821019445425801a444213801c58 12 4095 5 31 11 2047 20 1048575
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xba2dd02e81605b00580298b4c0a6053029813859c04e0248b24092049024811058804400e507003801714b805c002b0100080001 0x2a349a13895134920388f0346a23c9912894124028288e0249a2389923401934910388d0344223c9512894124018288c0249223802a3491138019340403400a3c8f1288e1248d0288c024a145d9f45aa6456a3455a235ea135da034e9f34d7b2497124102a3d9e23a9d2399c2389b23602a3502a3467231621595c151551494b1410193d9813a9713996138931360193501934401311704d050450e03d9003a00839008388b0368a03589034008316a2388713801934008388603402b5e02b5d02b557f3527a34a02b4602a5602a558524e7724a842466f24202a3e7f23d0192d8312901925321210282d00829028250082100a34 13 8191 6 63 11 2047 20 1048575
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c8095a9219018c28068008008005565024c24c04a14434404404403c43c00d80c00c0082080080042040021020001 0xb845ea145dbb35aba359b3356a1351b3346b934502a4dbf24902a45752417c239722310194dbe149019454f141561394c1310c04d00849bd045008411803d06035a8344a53540195c451506a23802a3442138019340083804034bb45eba45db24559f452b9356b2355b834e9f34d02a3db723902a356f231631595d1510193db613901935461311503d00839b50350083100b5cad15000b5cac1504545cac45cad35c0195cad34eac349a7342a4341b245ea045db335ea235db334eb2349a6342a334102a5d7725902a55b1251b015e0195d0195c5115901955af152ae151ab150aa05d008590805500851a835ca7150a535ca415000b5400b44 12 4095 5 31 11 2047 20 1048575
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_6 (Nat.sub p 192)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0xbd4937a526f42280b4fb58bd6b176d5ab5ab4eb54736a4e6d41a80b4baa69d54d26a928d515eaa2a554546b1a756349aa2a15417405a3d3b5ca72a11315a91ae52150898ab12d7a25aec4b4e8969b128ea251cc4a388946d328e2651a4493a89273124e250944a1248926d228e2449c4483a8c251184923014460248906d120d6241a00b43862710c0d20d2741a46832520292df9273f2467e47afc4a40521ba45e748a4e8d69d12f3c128744b4e8959d1293a12901476cb179962932a5e654b4d8d01b5a036150654acd08f1a09434024654a4ca8f5949480a335f8b2bf1457ca72f9465f27c0252d622cac4515829cb0519609f2c12d012869d1793a292a4504e4b49c57938ad271564e2a49c4f8049d9bc5e378a495140dd291b95e470286e56914a81b95641278824b1040a1b9523727c6e4b4dc0b1c34e3868474d00e0a11c13a37028024cc89291124a222bc44568b9ae173502f6805c50088ab1514c2a2885405088a91114e22294445188cae11954230284450804918fb491f68a0213c69ae8e1381a6a23413804238745e0e8a41cd7839ad09340136802454039ab07a380f2701cd48041f8145e028b41294024a801456028a404d7809a902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 192 bds_41 (dagTraceF m_41 s_41 7 f_41) (cur_41 0) s_41 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 192 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := nj_41_5
theorem lb_41 : LowerBin m_41 s_41 g_41 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def g_42 : Nat := 0x1117155f151f1f5f
def ep_42 : Nat := 0x4080a000000044800000a400006004a000a00400006040a040e0e0a11121000101010001114155015101050
theorem epk_42 : ep_42 = edgePack fullMask g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 9, g_28), (m_29, s_29, 8, g_29), (m_35, s_35, 8, g_35), (m_33, s_33, 7, g_33), (m_31, s_31, 7, g_31), (m_34, s_34, 7, g_34), (m_32, s_32, 6, g_32), (m_27, s_27, 6, g_27), (m_30, s_30, 6, g_30), (m_26, s_26, 6, g_26), (m_11, s_11, 5, g_11), (m_19, s_19, 5, g_19), (m_40, s_40, 8, g_40), (m_20, s_20, 5, g_20), (m_41, s_41, 8, g_41), (m_38, s_38, 7, g_38), (m_7, s_7, 4, g_7), (m_23, s_23, 5, g_23), (m_24, s_24, 5, g_24), (m_8, s_8, 4, g_8), (m_36, s_36, 8, g_36), (m_14, s_14, 5, g_14), (m_9, s_9, 5, g_9), (m_1, s_1, 4, g_1), (m_17, s_17, 5, g_17), (m_37, s_37, 6, g_37), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_39, s_39, 7, g_39), (m_0, s_0, 4, g_0)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_29
  · exact lb_35
  · exact lb_33
  · exact lb_31
  · exact lb_34
  · exact lb_32
  · exact lb_27
  · exact lb_30
  · exact lb_26
  · exact lb_11
  · exact lb_19
  · exact lb_40
  · exact lb_20
  · exact lb_41
  · exact lb_38
  · exact lb_7
  · exact lb_23
  · exact lb_24
  · exact lb_8
  · exact lb_36
  · exact lb_14
  · exact lb_9
  · exact lb_1
  · exact lb_17
  · exact lb_37
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_39
  · exact lb_0
theorem sub_42 : ∀ b ∈ bds_42, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_42_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbdc2abcf5aea12ba80ada22a5239b3c638698512211067b129e90670d31c0066712197895af6132733e5c8f8023dc08f7003cc20f3003cc00ef08331188dfd155c41feb002f80001 0x7c97001a5404a93004a4804291004a400161700184000a0a0058240035bc00d6b00359c00d630071bc01c6b00719c01c6300317c00c5b00315c00c53042dbc07b6e042dac09b6a042d9c09b66042d8c07b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e00ed340ba6f0809ac0ba6707898c00a5f00296c00a5700294c01a4f00692c01a4700690c0ba3f0228f410a3b0128e40ba370228d410a330128c40396f00e5ac0396700e58c0095f00256c0095700254c0194f00652c0194900651c0194300e5040193f0064f40193b0064e4019370064d40293300a4c40392f00e4ac0392700e48c0286f00a1ac0286700a18c0085f00216c0085a00215c0085600214c0184f0061380284d0161300184b00611c0184500610c0184200a0fc0583e00a0f40183b0060e4018370060d4018330060c8018310060c00282f00a0ac0282700a08c0081f00a06c0281a00a05c0381600a04c08b4c02ad2008b44026d0007b4c06cd2008b4401ed0004a480229100394804a51008b4d006d1407a6e0269a809a6601e98800a5e00296800a5600294801a4e02293401a3e00e8e801a360068c80393900e4c40392d00e4a40392500e4840085a0021580184e0061240184200a1040284000a0b40282900a0940282100a068038160035bc00d6b00359c00d630071bc1c46b00719c1a46300317c00c5b00315c00c53022dbc07b6e022dac09b6a022d9c08b66022d8c07b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52022d3c08b4e006d2c01b4a006d1c01b46022d0c193420229bc04a6b02299c04a6300297c00a5b00295c00a5302293c01a4b00691c04a4300e8fc03a3e00e8f40396f00e5ac0396700e58c0095f00256c0095700254c0394f00652c0194700e50c0393f00e4f40293b00a4e40293700a4d40293300a4c40392f00e4ac0392900a49c0392300e4840286f00a1ac0286700a18c0085f00216c0085a00215c0085600214c0284f0161380184b00611c0284300a1080283f00a0f40283b00a0e40283700a0d40283300a0c40282f00a0b40282b00a09c0282500a08c0081f00a06c0281a00a05c0381600a04c00d6f0035ac00d6700358c01c6f0c11ac01c670b518c00c5f00316c00c5700314c0bb6f0acdac0bb670a4d8c00b5f002d6c00b57002d4c0bb4f006d2c01b4709cd0c03a6f00e9ac03a6700e98c00a5f00296c00a5700294c03a4f00692c01a4700e90c03a3f00e8ec03a3700e8cc0396f0985b80396b00e5a8039670845980396300e5880095f0025780095b00256800957002558009530025480394f0745380194b006528019470065180394300e5080393f0124f80393b00e4e8039370604d80393300e4c80292f00a4b80292d00a1bc0286b00a19c0286300217c0085b002168008570021580085300a13c0584e00612c0184700a10c0284200a0fc0283b00a0dc0283300a0ac0282a00a0a40282700e0980282300a0840281700e058028150075f801d7d0075d40dd720035a800d660071d801c750031b800c6a00319800c620071780dc5d02ed3404b4902ed1404b410169f809a7a0169d807a720029b800a6a00299800a6200697801a5a00695801a5201693805a4d0169300aa4a0169240aa4801691805a4501691009a4201690409a400128f810a3a0168d804a3201a5340394901a5140394100a4b80292d00a1e805876006178018520161380284d0161300284900a1140284200a1040284000a0e80583600e0b80282d00e0780281900a0480281100ed30029400164f00793000a0e0058340075f40dd7a0075d801d750071f801c7d0031b800c6a00319800c620071780dc5d02ed3404b4902ed1404b410169f809a7a0169d807a720029b800a6a00299800a6200697801a5a00695801a5201693805a4d01693010a4a01692410a4801691805a4501691007a4201690407a400128f810a3a0168d804a3201a5341094a00e524039480545180694501a5100394100a4b80292d00a1e8058760061780185200a1340284a00a12402848016118028450161100284100a0e80583600e0b80282d00e0780281900a0480281101693010a4801691010a40016130028400371f804c7d0131d404c720031a800c6602edd804b75002db800b6a002d9800b6204cd7801b5a006d5804b52012d3804b4d0169f809a7a0169d807a720029b800a6a00299800a6201697801a5a00695813a5201293804a4a01291804a420128f804a3d0128f004a3a0168e410a380128d805a350168d004a320128c404a300124f40493a00e4e4039380124d80693501a4d00393100a4b80292d00a1e8058760161780285200a1280484600a0f40283a00a0e4028380120d8028350160d00283100e0b80282d00e0780281900a048028110169300aa4801691010a40016130028400131f404c7a0371d804c7504f17804c5202edf804b7d002db800b6a002d9800b62044d7801b5a006d5804b52012d3804b4d0169f809a7a0169d807a720029b800a6a00299800a6201697801a5a00695813a5201293804a4a01291804a420128f804a3d0128f004a3a0168e410a380128d805a350168d004a320128c404a300124f40393901a4d40393100a4b80292d00a1e8058760161780285200a1280484600a0f40283a00a0e4028380120d8028350160d00283100e0b80282d00e0780281900a048028110169f005a740169b010a6801699007a600161d00286801619013c7e0131c800c6a00319804c5d00716801c560071540f37e012de80db76012dc800b6e002da800b66002d8801b5e012d7401b4e006d3405a7e0429e805a7602a9c800a6e0029a800a6600298801a5e00696801a5900696001a5600694805a5104e94004a4e01292805a4904292004a4601290804a4101290004a3e0128f404a3c0128e805a390428e004a360168d405a340128c804a310128c00394900e5040493d0124e80393900e4e00493601a4d40693400e4c40292e00a4b40287a0161d80185e0061480284a0121180283d00a0e80283900a0e00483600a0d40583400a0c40382e00a0b40381e00a0640281200a04400d6f0035ac00d6700358c01c6f0271ac01c6702718c00c5f00316c00c5700314c09b6f026dac09b67026d8c00b5f002d6c00b57002d4c10b4f006d2c01b47042d0c06a6f01a9b402a6b01a99c06a6500e98c00a5f00296c00a5700294c06a4f00692c01a4700e90c06a3f00e8ec06a3700e8cc059670165980596500257c0095e0025740095c00256c0095a00255c009560265541495400254c0095202653c1094e00652c0194a00651c0194602650c099420264fc0493e0264ec0893a0264dc089360264cc0493200e4bc0392e00a4ac0292a00a49c0292600a48c0292200a1bc0286d00a1ac0286700a1940286300217c0085b00215c0085300a13c0584e00612c0184700a10c0284200a0fc0283b00a0e8028370160d80283300a0bc0282b00209c0282300a07c0281d00a06c0281900a05c0281500a04c028110035bc00d6b00359c00d630071bc07c6b00719c07c6300317c00c5b00315c00c5301edbc07b6b01ed9c07b63002d7c00b5b002d5c00b5302ad3c01b4b006d1c0ab4301a9bc06a6d00e9ac06a6701a99402a6300297c00a5b00295c00a5301a93c01a4b00691c03a4301a8fc03a3b01a8dc03a330165bc0596e0165b40095f0025780095b00256800957002558009530025480794f02a5380194b006528019470065180794301e5080793f0124f80793b01e4e8079370224d8079330124c80392f00e4b80292b00a4a80292700a4980292300a4880286f00a1b40286b00a1a8028670161980286500a18c0085f00216c0085700214c0284f0161380184b00611c0284300a1080283f00a0ec0283700a0cc0282f00a0ac0082700a08c0281f00a0740281b00a0680281900a05c0581600a0540381400a04c028110061600585401613002840006db005b6004e9b00926001a5b0019600161b00186001cd2000b4401892013a4400e5200694400a1200584402d17c0a45b02115c05453006d7c01b5b006d5c01b53002d3c01b4b002d1c00b4304e97c13a5b04e95c13a5304e93c13a4b04e91c13a430068fc01a3b0068dc01a3301a57c0395b01a55c0395301a53c0194b00651c019430064fc0193b0064dc0193301a4bc0392b01a49c0392300a17c0285b00a168028570161580285300a13c0584e00612c0184700610c018420060fc0183e0060ec018370060cc0183200a0bc0282b00a0a8028270160980282300a07c0381e00a06c0081700a04c028120035bc00d6b00359c00d630071bc01c6b00719c01c6300317c00c5b00315c00c5304edbc13b6b04ed9c13b63002d7c00b5b002d5c00b53006d3c01b4b006d2401b47006d0c13b4101a9bc03a6b01a99c03a6300297c00a5b00295c00a5300693c06a4d00692c01a4700691401a4301a8fc03a3b01a8dc03a330425bc0796e0425ac0996a04259c0996604258c0796200257c0095e0025740095c00256c0095a00255c009560425540415400254c0095200653c0194e0165341093f0124f81093b0224e8109370224d8109330124c80192f0064b80292b00a4a801927006498019230064880286f00a1ac0286a00a19c0586600a18c0085f00216c0085700214c0184f0061380284d0161300184b00611c0184500610c0184200a0fc0283b00a0e8028370160d80283300a0bc0382e00a0ac0082700a08c0282200a07c0381e00a0740181b00606401817006054018130060480181100604000d6f0035ac00d6700358c01c6f0431ac01c6704318c00c5f00316c00c5700314c08b6f012dac08b67012d8c00b5f002d6c00b57002d4c08b4f022d3801b4b006d1c04b43042d0806a6f00e9ac06a6700e98c00a5f00296c00a5700294c06a4f00692c01a4700e90c04a3f01a8f402a3b01a8dc06a3500e8cc0896f01e5b80896b0225a8089670265980896301e5880095f0025780095b00256800957002558009530025480894f0425380194b0065280194700651808943022508059370164d80593500e4bc0392e00a4ac0292a00a49c0292600a48c0292200a1bc0286b00a1a8028670161980286300217c0085b00215c0085300a13c0584e00612c0184700a10c0284200a0fc0283d00a0ec0283700a0d40283300a0bc0282b00209c0282300a07c0281d00a06c0281900a05c0281500a04c028110035bc00d6b00359c00d630071bc1646b00719c1446300317c00c5b00315c00c5304edbc1236b04ed9c10363002d7c00b5b002d5c00b5304ed3c01b4b006d1c0e3430169bc05a6e0169ac0d26a01699c05a6601698c0c26200297c00a5e00296c00a5a00295c00a5600294c00a5201693c05a4e00692c01a4a00691c01a4601690c032420168fc04a3e0168ec0223a0168dc05a360168cc04a3201a5bc0396b01a59c0396300257c0095b00255c0095301a53c0194b00651c0394301a4fc0393b01a4dc0393300a4bc0292e00a4b40286f00a1ac0286a00a19c0586600a18c0085f00216c0085700214c0284f0161380184b00611c0284300a1080283f00a0ec0283a00a0dc0583600a0cc0282f00e0b80282d00a07c0381e00a06c0281900a04c0281200a04400c5f00316c00c5700314c01b5fb44d6c01b57ae0d4c00b4f002d2c00b47002d0eb525faa496e932579f494c00a4f00292c00a4700290e7523f0068ec01a379c08ce6215f91c56e1515781c54c0094f00252c0094700250df513f0064ec019377684cdce12f6ec4ad7212754c48d3b05f00a16cf705700a14c0084f00212c0084700210ce503f2640f80183b0060dc028331e80c86702f00a0ac3102700a08c1701f00a06c0101700a04c0003f 18 262143 7 127 11 2047 22 4194303
def cc_42_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b62a2d01862a6178285c06140683439e84a79021bb526dc21b20a5dfd5416d481091e8347804fc443e810d74634c20b0462b418884a147b4429e10a0042800f6280571004200002 0x1b58766a016d31f9a405b4472680129204522028480b088160f02d3703a6a074cc16988052f00a5a014ac02949e92701a4a0348ce4908251f02a3a0546c0a8c86cb70b962012b4025583496839290b24a0e484143505866010b4021582c27028420907c0a0c814168282a0505216098141284824050420a0682c0b08b440b488061601d3200a5c3b4a80a8d0349204824038f8ed1c1d13e06a780d4e8e49c03d3609a64072501a490143c058740b098060801f3f03e7d01afa035e406ba80d71038fa371e40e3abe4710b6fc16df42dbe06b7a0b6f21ade02dbb05b750b6e836dc82db8bc3700b6dc26da82db307b62016bc02d6805ab00b520b69c06d280da338342114fa129e4453a84a710547c0a8f46cbf0b97d1b2dc0e5a45cb103961012b402558349e839390b26a0e4c4143e8287a050f20a1e02c3b028750b0e80a1c4143505866010b4021582c27028420907c0a0f4241702829050440a084140d058160d49826920852206a40072501a4902c2602840218fc371e86e3b12c72018dc031a8063300c62038bc0f1742dbf3637a0b6ec2adc805b700b6a016cc02d880daf01b5a036ac06d482da705b4d0b69842d282da490b480b68c16d142da206b420b6821ad00452684a491148a12904151f02a3d252fc2e5c804b500966032b4065640cab039510328c065142c9f0693d0d2780e4e42c9a85932072620e4c0249704922050f4161d8043500866030bc061482c270284d0b0980a124142282842050820a100241f0283d0905c0a0a414110282105034160584d2606a48154881a9001ca4069440b0980a10025a408b440f4981a9205d2206a400d2980e50014240584401ade035ac06b380d63038ded11ac0e33b3463018be0316c062b80c53116de12dac45b384b63016be02d6c05ab80b531169e06d2c0da384b430d4de1e9b8353586a6a0d4ce26998353186a62014be02978052d80a5a014ae02958052980a520d49e2e9380d2581a4a0348e06918352186a420747e0e8f8151d82a3a0546e0a8d8151982a320d2de1a5b81cb586967072c62e58804af8095b012b40255c04ab009530d29e1a5380ca581947072862e508149f8393b112741a4dc349b039330b24e164982c928286f050d60a1a8143385866050c60217c042d80857010a60a13c2c270184b0308e0a10c14210283f05076020dc14198282f0505a0a0ac1414828270504a0a08c14108281f0503a0a06c140b8281505026035bc06b580d6701ac6071bf323581c67c28c60317c062d80c57018a616dbc2db705b6bbe6d416d9c2db305b63bc6c402d7c05af00b5b016b402d5c05ab00b53016a416d3c2da701b4b0369406d1c0da305b4390684229bc253588a67094c60297c052d80a57014a62293c0d2581a47094860a8fc151f02a3d802de2e5adb8b38b963012be0256c04ab809536a29e0652c0ca38b9430b27ec84f42c9d839390b26e164d42c99839310925e224ac449384923050de0a1ac1435028670b0cc0a18c042f8085b010b40215c042b008530509e161380c2581847050860a108141f8483e0507a0a0bc24170282b050520a08c1411028210503e0a06c140d028170b02c0a04c0ebf01d7d03aea375c806b500d66038ec071d4063700c6a018cc031880e2f0dc5d1769a12d245da284b410749a0e9241d2283a410f2fc0e5e84cbb03972012dc025a804b300962032bc065680cab019521329c0e5344ca60394a072920e52054a303945152880e5081ca0839400927c0e4e8e09b039320525c0a4b4043500866030bc061481426828490508a0a1041415028290704c0a0841c0b02815076981e4f01c9803b4c03afa375e80ebb01d75038fc071f4063700c6a018cc031880e2f0dc5d1769a12d245da284b410749a0e9281d2483a485e48c0e914952203a410f2fc0e5e84cbb03972012dc025a804b300962032bc065680cab019520f29c0e5343ca60394a072920e52170a303945252880e5081ca0839400927c0e4e8d09b039320525c0a4b4043500866030bc061481426828490508a0a1041415028290704c0a0841c0b02815252980e52094a203940178fc131f4263a84c72018d4031985dbb04b75016dc02da805b300b62586bc06d680dab04b520969c12d341d1e83a3a074720e8e0251b03a35254680e8c43cbf0397a132ec0e5c804b70096a012cc0258900af0195a032ac0e54824a70394a0928c0e508249f0393d092780e4e81c9c839380926c0e4d4949a03932072620e4c014970292d010d4021982c2f028520507a0a0e4141a82831050540a0a41c13028210702c0a054f8ae01954252980e52054a2039400b0980a100263e84c7a178ec131d45e2f04c52176fc12df405b700b6a016cc02d8951af01b5a036ac12d4825a704b4d0747a0e8e41d1a83a310f2fc0e5e84cbb03972012dc025a804b3009623c2bc065680cab039520929c0e52824a3039420927c0e4f4249e0393a072720e4e0249b03935252680e4c81c98839300525c0a4b40435008660b0bc0a148141e8283a050720a0e0241b028350b0680a0c41415028290704c0a0841c0b028150f2f88c5d03cb603968252c80e5805e3f04c72018d403198262e81c5a038ac0715541bf04b7a1b6ec12dc805b700b6a016cc02d880daf04b5d0369c06d341d2483a410747a0e8e81d1c83a380946c0e8d4951a03a31152fc0e5e910bb03972012dc025a804b300962032bc065680cab019520929c0e52824a3039420927c0e4f4249e0393a072720e4e0249b03935252680e4c81c98839300525c0a4b4043500866030bc06148141e828390506a0a0c41415028290704c0a0841c0b0281507ade0f5b81eb680c6f018d60319c063180c5f018ba0316c062c80c57018aa0314c062881b6f0f6d606d9c3db181b5f036ba1ed6c55ac81b57036aa1ed4c3da880b4f0169602d1c05a187a6f0f4d61e99c3d3187a5f0f4ba1e96c252c87a57114aa1e94c252880a4f014960291c05218aa3f03476068dc55198296f072d60e5a41cb383963072c20a57c14ae8295b052b20e55c1caa82953052a20253c04a580947012860e4fc0c9d81937072660e4bc1c9583927072460a1bc14368286b050ce0a19414318285f050ba0a16c142c82857050aa0a14c14288084f010960211c04218283f0b07c060ec0c1b82833050640a0bc141582827050460207c140d8281705026271a80e3301b6e076d406d980db100b5e016b402d5805a901b4e1369a228f4251c88a35094620e4f41c9c839350726202168042b0184e030840a0f4141c82835050620a0681c0b08b7c096e0909f0253c09a74094e08c9b04d3203928252480f5bc1eb703d6d018de031b4063580c69018ce03194063180c61018be0316c062b80c53036de06db44db589b69036ce06d944db1a5361036be26d6c0dab89b530169e02d2c05a380b43134de229b44d3584a69134ce229944d3184a61134be2696c4d2b89a530149e0292c052380a431747e068ec0d1ba2233072de0e5b414b582969052ce0a59414b182961072be0e56c1cac82957072a60e54404a78094b0128e0250c1c9f8193b0326e0e4cc1c978392b0724e0e48c14378286d050d60a1a4143382865050c60a184142f8285d050b60a15c142a828530109e0212c0425008470108c0210c141f8583e03076060dc1419828320505e0a0ac1413828230103e0a06c140d028170702c0a04c952604a4821488129001c94129240b0b8061001da20583c 18 262143 7 127 11 2047 19 524287
def cc_42_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc672c581c482b3a2b380ae8aae01ad02a908a802a781a6829e909e809d829c829b829b809984928e8e88888c497f440a44003420330232813182291100520000 0x6b780d6b01ace0358c0e3787c6b038ce1f18c062f80c5b018ae0314c3db787b6d096d61ed9c45b282b63016be02d6c05ab80b531169e06d2c0da384b430b4de169b82d3680a5f014bc0296c052d00a57014ac0294c052907a4f1549c0692c0d2501a470348c1e90c3d2104a3f0947c0a8ec151d02a370546c0a8cc15190796f0f2d61e59c3cb18095f012b60255c04a98a94f032960651c54a18493f11276224dc24998792f0d25a1e4ac1c94879270d24a1e48c1c908286f050da0a1ac1435028670b0cc0a19414318085f010b60215c04298284f0b09c0612c0c2382843050840a0fc141d80837050660a0bc14168282b050540a0a41413858260504a120901411828210503e0a06c140b82813116880a0e02c1a01c6e038da03168062b08b4dba69570d1845a288b44b44da269a84d33542650b49a269282d2305a450b4880e5241ca08286a0b0cc02168042b0284d050941611814228483e05064120b80c110281a0b02d691c00e3605c60b04f01e9c04d32018680b0c8161300c10512641168802912c1be09b74ae4b81e8f02c2e01830090580a0802c260182003040160f00c085557c01ae0071f02e3854460116f806dc03d3e09a68a04c14c5f05cb80587c030e0161300c105126c9a248161300c1000a440b0981e9b269320584c030401edf281ba00a6c9e4c938970252602a44134782e4a260920585c030600a0a024120ba5c074782e4e0349a0585c03060120b0141001b580b6a022d200da003a3c172a01a4b05c900585c0b078060c00c1000d6f01ad60359c06b181c6f038dc071ac0e3381c63b68c40317c062d80c5a018ae03158062988b6f096d622d9c25b180b5f016b602d5c05a981b4f1169a06d2c0da381b4503687649bc3d375626b134d54899c4d334b2630f4c40297c052f00a5b014b40295c052b00a53014a40693c0d2705a4d0347e068f8151d82a3a0346e068d80d1981a32822de2e5adc0b38b963012be0256c04ab809530329e0652c0ca481947032862e504249f8893b1126e124ce50978692d172560e4a6489386925172460e48414378286b050d40a19c2c3302863010be0216c042d00857010ac0214c0c278184e0509a161300c25818470308a0610c0c210283f0907c0a0ec041b82833050640a0bc24170282d03056060a40c138182503046060880c10818200503e0a06c140d028170b02c0a04c0dac443500b6982ad202da2433400d2780e4c02c2602840074dc169a82d3303a62014bc02968052b00a528c49c069280d23432420947c0a8e8151b02a322529c2e5083496839290b24a0e484042d008560b09c0a1081416828290504a0a084140d058160b488161301d360696c030c1111a00e3204b68116c81e9f04d3a06a6c864d10899035300b9400d2580e4801434058640b098060801f3f03e7d01ada035a406b280d61038db1d1a40e3292c610b6fc26de82dbb07b720b6dc16db42db612b6a0b6d314da02db305b650b6c81ad882db086b60016bc02d6805ab00b520b69c06d280da341342114da4a9a8253484a68174cc22994453204a610547c0a8f45cbd039791b2ec0e5c46cb30b9652529c2e5082c9f0693d0d2780e4e42c9a85932072620e4c0143d05876050da0a1a81434828680b0cc0a1942c3202861010b4021582c27028420907c0a0f4241702829050440a084140d05816 16 65535 7 127 11 2047 19 524287
def cc_42_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd1c312c3bbb22b5f2a5cf677409d60e75019510a1ded8387dd4f366dcd99045dd117308545112f444b4112d004a42117a337dc4abe721b2885031d87873061be1c47d00e2780071 0xd6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5306b6f0ab6e11b6b0db6a06b670db6611b630ab6200b5f00b5e00b5b00b5a00b5700b5600b5300b5201b4f01b4e01b4b01b4a01b4901b4801b4701b4601b4301b4211b417f34008a6f04a6b08a6704a6300a5f00a5b00a5700a5301a4f01a4b01a4701a4303a3f03a3e03a3d0696f0396b06967039630095f0095b0095a0095700956009530194f0194b01947019430493f0493e0493d0492f0492e0392b039290392304922039210286f0286b02867028630085f0085d0085b0085702855008530184f0184e0284d0283f0283d0283b02839028370283502833028310282f0282d0282b0282702825028230281f0281d0281b02817028150281317c5f15c5b17c5715c5301b5f01b5b01b5701b5301b4f01b4b01b4701b4304a5f04a5b04a5704a5300a4f04a4b00a4700a4301a3f01a3e01a3b01a3701a3301a320395f0395b03957039530094f0394b00947009430193f0193e0193b0193701933019320392f0392b0392a0392704926009230285f0285b02857028530284f0284d0284b0284702845028430183f0183e0283d0282f0282b02827028230281f0281b028170281300c5f00c5b00c5700c5301b5f01b5b01b5701b5300b4f00b4b00b4700b4304a5f04a5b04a5704a5300a4f00a4b00a4700a4301a3f01a3e01a3b01a3701a3301a320395f0395b03957039530094f0094b00947009430193f0193e0193b0193701933019320392f0392d0392b0392a039270492603925009231085f1085b10857108530084f0084d0084b0084710845008430183f0183e0183b0183701833018320482f0282b02827028230381f0281b028170281300d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5304b6f04b6b04b6704b6300b5f00b5b00b5700b5301b4f01b4e01b4b01b4701b4301b4203a6f03a6b03a6703a6300a5f00a5b00a5700a5301a4f01a4e01a4b01a4701a4301a4203a3f03a3d03a3b03a3a03a3704a3603a350396f0a96e0396b0396a039670d96603963039620095f0095e0095d0095c0095b0095a0095700956039557d15400953009520194f0194e0194b0194a019470194601943019420393f0493e0393d0392f0392e0392d0286f0286b02867028630085f0085d0085b0085702855008530184f0184e0284d0283f0283b02837028330282f0282b02827028230281f0281d0281b0281a02819028180281703816028157c014028130281100c5f00c5b00c5700c5301b5f01b5b01b5701b5300b4f00b4b00b4700b439825f9725b942579025300a4f00a4b00a4700a4301a3f01a3b01a3701a338f15f8d15b8c1578a1530094f0094b00947009430193f0193b01937019338912f8812b7e1277b1230285f0285b02857028530084f0084d0084b0084702845008430183f0183e0283d0282f0282b02827028230281f0281b028170281301d7e01d7d01d750dd7200d6a00d6601c7601c7500c6e00c6a00c6600c6201c5e0dc5d04b4d04b4904b4504b4107a7e04a7a09a7604a7200a6e00a6a00a6600a6201a5e01a5a01a5601a5209a4e04a4d09a4c04a4a04a4904a480aa4604a450aa4404a4204a4104a4002a3e02a3d0d94d0394912945039410492d039296c125039210185e018520284d0284902845028410283a028390483602831048260282504b4c07a3c04a3004b4c01d7d0dd7a01d7601d7501c7e01c7d00c6e00c6a00c6600c6201c5e0dc5d04b4d04b4a04b4904b487834604b4511b4404b4107a7e04a7a09a7604a7200a6e00a6a00a6600a6201a5e01a5a01a5601a5207a4e04a4d07a4c04a4a04a4904a487724604a4511a4404a4204a4104a4002a3e02a3d1294d0394912945039410492d039296a125039210185e018520284d0284902845028410283a028390483602831048260282504d6f04d6e04d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5101b6f07b6b01b6707b6301b5f01b5d07b5b0ab5901b5701b5507b5307b5100b4f00b4b00b4700b4302a6f04a6b04a6904a6704a6304a6102a5f02a5d02a5b02a5904a5704a5502a5302a5100a4f00a4b00a4700a4304a3f01a3b01a3704a330796f0796b07967079630795f0695d0795b03959079570695507953039510094f0094b00947009430a93f0193b019370a9330492f0492b04927049230286f0286d0286b0286702865028630285f0285d0285b02859028570285502853028510084f0084b00847008430283f0583e0183b0183702833028320082f0282b02827028230281f0281b028170281309c6a01c6601b6e04b6a01b6601b6200b5e00b5a00b5600b5201b4e09b4d04a3d04a3904a3504a310693d0393906935039310184e018490184202841028400283d0283902835028310282a0482604d6f04d6e04d6d00c6f09c6e00c6d14c6c00c6b00c6900c6700c6500c6300c6200c6100c6000c5f00c5b00c5700c5301b6f01b6d09b6b09b6901b6701b6509b637436101b5f09b5b01b5709b5300b4f00b4b00b4700b4304a6f04a6d02a6b02a6902a6702a6502a6302a6104a5f04a5b04a5902a5704a5304a5100a4f00a4b00a4700a4304a3f01a3b01a3704a330996f0696d0996b03969099670696509963039610995f0995b09957099530094f0094b00947009431393f0193b01937139330492f0492b04927049230286f0286d0286b02869028670286502863028610285f0285d0285b0285702855028530084f0084b00847008430283f0583e0183b0183702833028320082f0282b0282a0282704826028230281f0281b028170281300d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5311b6f07b6e11b6b09b6a11b6709b6611b6307b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5201b4f01b4e04b4d04a6f04a6b04a6704a6300a5f00a5b00a5700a5301a4f01a4b01a4901a4701a4304a4101a3f01a3d01a3b01a3901a3701a3502a3302a311396f1096b13967109630095f0095b00957009530194f0194b01947019431193f0693d1093b03939119370693510933039310492f0492b04927049230286f0286b02867028630085f0085b00857008530184f0184e0284d0584c0184b018470184501843018420283f0583e0283d0183b018390183701835018330183201831018300082f0282b0282a0282704826028230281f0281b028170281311a4c04a480aa4404a4003e7e03e7d00d6d00d6900d6500d6101c6d7146901c6512c6104b6d04b6a04b6904b6812b6604b6511b6404b6107a7e04a7a09a7604a7206a6e04a6d06a6c04a6a04a6904a6812a6604a6511a6404a6204a6104a6000a5e00a5a00a5600a5213a4e01a4a01a4604a4202a3e02a3d0d97a039790d976039710d9660d9651294e139420492d0392906925039210286d0286902865028610584e028420283a028390483602831048260282504b4808b4411a4c04a4811a4404a400584c0284003e7e03e7d00d7d00d7900d7500d7101c7d0dc7901c756f47104b7d04b7904b7504b710da7e04a7d11a7c04a7a04a7904a7806a7604a7506a7404a7204a7104a7007a6e04a6a09a6604a6200a5e00a5a00a5600a5213a4e01a4a01a4604a4202a3e02a3d0d97e1297d0d96e039690d962039610095a009560492d0392906925039210587e0287d0587c02879028750287202871028700584e028420283a028390483602831048260282510c7e0dc7a0dc7612c7200c6e00c6a00c6600c6201c5e03c5d04b4d04b4904b4504b410aa7e04a7a13a7604a7200a6e00a6a00a6600a6201a5e01a5a01a5601a5206a4e04a4d06a4c04a4a04a4904a4810a4604a4510a4404a4204a4104a4002a3e02a3d1297e109720096a009660195a01959019560395101946019450493e049320492d0392906925039210185e018520284d0284902845028410283a028390483602831048260282506b4c0ab4806b4409b4006b4c6b34806b4407b4004a480ba44039480694407a6e09a6a09a6607a6200a5e00a5a00a5600a5201a4e06a4d04a3e03a3a03a3604a320095a009560694d019450493e049320492d0192901925019210184e018490184202841028400283a048360282d02829028250282100d6f00d6b00d6700d6301c6f6c46b01c676a46300c5f00c5b00c5700c5306b6f06b6e06b6b09b6a06b6706b6606b6307b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5206b4f06b4e01b4b01b4a01b4701b4606b436934204a6f04a6b04a6704a6300a5f00a5b00a5700a5304a4f01a4b01a4704a4303a3f03a3d02a3b02a3902a3702a3502a3302a310696f0396b06967039630095f0095b0095a0095700956009530694f0194b01947039430493f0493e0493d0492f0492e0392b0292703923049220286f0286b02867028630085f0085b00857008530284f0584e0184b0184702843028420283f0283d0283b02839028370283502833028310082f0282b0282a0282704826028230281f0281d0281b02817028150281300d6f00d6b00d6700d6301c6f7946b01c677646300c5f00c5b00c5700c5304b6f04b6b04b6704b6300b5f00b5b00b5700b5304b4f01b4b01b4704b4304a6f7526e04a6b04a6a04a677326604a6304a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5204a4f7224e01a4b01a4a01a4701a4604a4304a4202a3f02a3e02a3d7016f1396b6e167139630095f0095b00957009536d14f0194b01947139430493f0493b04937049330492f0492d0492b03929049276812504923039210286f0286b02867028630085f0085b00857008530284f0584e0184b0184702843028420283b0283a02839028370483602833028310282704826028250281f0281b028170281301d7e01d7d01d750dd7200d6a00d6601c7601c7500c6e00c6a00c6600c6201c5e0dc5d05b7e09b7a05b7607b7200b6e00b6a00b6600b6201b5e01b5a01b5601b5205b4e05b4d05b4c0ab4a05b490ab4805b4605b4505b4409b4205b4109b4008a4d04a4908a4504a4102a3e02a3d0d94d0394912945039413413d0393905935039310287a058760086a008660185e018520584e0284d0584c02849028450284202841028400483e0283d0482e0282902822028210281a0581601a5809a5005a4401a6e01a6a05a6601a6200a5e00a5a00a5600a5201a4e01a4a01a4601a4204a3e02a3a02a3602a320692d0392906925039210085a008560184e018420282d0282902825028210281a058165d35005b4c07b4008a44028480584404b4c5c25002a4005a3c07a30028380583401d7d0dd7a01d7601d7501c7e01c7d00c6e00c6a00c6600c6201c5e0dc5d05b7e09b7a05b7607b7200b6e00b6a00b6600b6201b5e01b5a01b5901b5801b5601b5205b515b35005b4e05b4d05b4c6534a05b496434805b4605b4505b4407b4205b4107b4008a4d6324a04a4904a486224608a4508a4404a4102a3e02a3d1294d0394912945039413313d0393905935039310287a058760086a008660185e018520284d0284a0284902848058460284505844028410483e0283d0482e0282902822028210281a0581609c6a01c6601b6e05b6a01b6601b6200b5e00b5a00b5600b5201b4e09b4d08a3d04a3908a3504a310693d0393906935039310085a008560184e018420283d0283902835028310281a0581600d6f00d6b00d6700d6301c6f09c6b01c6709c6300c5f00c5b00c5700c5308b6f08b6d02b6b08b6708b6504b6300b5f00b5b00b5700b5308b4f01b4b01b4704b4305a6705a6605a6500a5f00a5e00a5b00a5a00a5700a5600a5300a5209a4f6024e01a4b01a4a01a4701a4609a4309a4204a3f04a3e02a3b02a3a02a3702a3602a3302a320996f0996b09967099630095f0095b00957009533614f0194b019470b9430493f0893b08937049330992f0692d0992b03929099270692509923039210286f0286d0286b0286702865028630085f0085b0085a0085700856008530284f0584e0184b0184702843028420283f0283b00837028330282f0282d0282b02829028270282502823028210281f0281b0281a028170581602813 18 262143 7 127 11 2047 20 1048575
def cc_42_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5b9b86a0d99074542c35c2efbbaebaa85ea99cf64348825d2090082205e6c46c3b17bea574f5266e3c1b0ce44261b0636a0b5b02d000b4002d000b40029080a400290009420004a 0xd6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5310b6f05b6b10b6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d06a6f0aa6ea326ba226a06a67a02669f2630aa6200a5f00a5e00a5b00a5a00a5700a5600a5300a5201a4f01a4e01a4b01a4a01a4701a4601a4301a4205a3f05a3e10a3b10a3a06a3710a3605a3305a320896f0496b08967049630095f0095b00957009530194f0194b01947019430593f0493b08937049330392f0392e0392d0686f0386b06867038630085f0085b0085a0085700856008530184f0184b01847018430583f0383b06837038330482f0482e0482d0481f0481e0381b0381903813048120381103d6e03d6d00c6d00c6900c6500c6101b6d01b6901b6501b6101b5d01b5510a6d05a6909a6505a6110a5d09a5501a3e02a3d0496d04969049650496104959049510386d038690386503861038590385117c5f15c5b17c5715c5301b5f01b5b01b5701b5301b4f01b4b01b4701b4310a5f05a5b10a5705a5310a4f05a4b10a4705a4301a3f01a3e02a3d0495f0495b04957049530094f0494b00947009430193f0193e0193b0193701933019320492f0492b04927049230385f0385b03857038530084f0384b00847008430183f0183e0183b0183701833018320382f0382b03827038230381f0381b0381a03817048160081300c5f00c5b00c5700c5310b5f10b5b10b5710b5300b4f00b4b00b4700b4301a5f01a5b01a5701a5300a4f00a4b00a4700a4301a3f01a3b01a3901a3701a3301a310495f0495b04957049530094f0094b00947009430493f0493b04937049330192f0192e0192b0192701923019220385f0385b03857038530084f0084b00847008430383f0383b03837038330182f0182e0182b0182701823018220381f0381b038170081300d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5310b6f05b6b10b6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d04a6f04a6b04a6704a6300a5f00a5b00a5700a5301a4f01a4e01a4b01a4701a4301a4204a3f04a3b04a3704a330396f0396b03967039630095f0095b00957009530194f0194e0194b0194701943019420393f0393b03937039330392f0392d0392b0392a0392704926039250386f0a86e0386b0386a038679d06603863038620085f0085e0085d0085c0085b0085a0085700856038559c05400853008520184f0184e0184b0184a018470184601843018420383f0583e0383d0583c0383b0383a0383710836038359b03403833038320382f0482e0382d0381f0381e0381d00c5f00c5b00c5700c5301b5f01b5b01b5701b5300b4f00b4b00b4700b43e325f05a5be025705a5300a4f00a4b00a4700a4301a3f01a3e02a3dde15fdb15bd3157d01530094f0094b00947009430193f0193b01937019330592fce12bcc12705923ca05fc605bc2057bf0530084f0084b00847008430183f0183b01837018330582fb602ba902705823a701fa401b9e0179a01304d6f04d6e04d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5101b6f01b6b01b6701b6301b5f01b5d01b5b01b5901b5701b5501b5301b5100b4f00b4b00b4700b4304a6b0aa6a04a6908a670aa6604a6304a6108a570aa560da5500a4f00a4b00a4700a4301a3f01a3e01a3b01a3701a3301a320796f0a96b0a967079630795f0a95d0a95b039590a9571295507953039510094f0094b00947009430193f0193b01937019330492f0892b08927049230286f0286d0286b0286702865028630285f0285d0285b02859028570285502853028510084f0084d0084b0084702845008430183f0183e0283d0282f0282b02827028230281f0281b028170281300d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5304b6f0ab6e04b6d04b6704b6504b6304b6200b5f00b5b00b5a00b5700b5600b5301b4f01b4b01b4701b4304a670da6604a6500a5f00a5e00a5b00a5a00a5700a5600a5300a5201a4f01a4e01a4b01a4a01a4701a4601a4301a4204a3f04a3e04a3d0a96f0996b099670a9630095f0095b00957009530194f0194b01947019430493f0493b04937049330492f0492d0492b03929049271292504923039210286f0286b02867028630085f0085d0085b0085702855008530184f0184e0284d0283f0283d0283b0283702835028330282f0282d0282b02829028270282502823028210281f0281b028170281300c5f04c5b00c5700c5301b5f01b5b01b5701b5301b4f01b4b01b4701b4308a5f04a5b00a5704a5308a4f00a4b00a4700a4301a3f01a3b01a3701a330a95f0995b099570a9531394f0b94b139470b9430193f0193b01937019330492f0892b08927049230285f0285b02857028530284f0284d0284b0284702845028430183f0183e0283d0282f0282b02827028230281f0281b028170281300c5f00c5b00c5700c5301b5f04b5b01b5701b5300b4f00b4b00b4700b4308a5f0aa5e04a5b00a5704a530aa5200a4f00a4b00a4a00a4700a4600a4308a3f01a3b01a3701a330a95f0995b099570a9530094f0094b00947009431393f0b93b139370b9330492f0892b08927049230285f0285d0285b0285702855028530084f0084d0084b0084702845008430283f0283d0283b0283702835028330282f0282d0282b0282702825028230281f0281b028170281304d6f04d6e04d6d00c6f0dc6e00c6d9646c00c6b00c6900c6700c6500c6300c6200c6100c6000c5f00c5b00c5700c5301b6f01b6e01b6d01b6c01b6b01b6901b6701b6501b630db6201b619536001b5f01b5b01b5701b5300b4f00b4b00b4700b4308a6f0aa6e0aa6d08a5f0aa5e04a5b04a5904a530aa5204a5100a4f00a4b00a4a00a4700a4600a4301a3f01a3b01a3701a330b96f1296d0896b03969089670d9650b963039610a95f0995b099570a9530094f0094b00947009430193f0193b01937019330492f0892b08927049230286f0286d0286b02869028670286502863028610285f0285d0285b0285702855028530084f0084d0084b0084702845008430183f0183e0283d0282f0282d0282b0282702825028230281f0281b02817028131381000c5f00c5b00c5700c5301b5f01b5b01b5701b5300b4f00b4b00b4700b4304a5f04a5d04a5b04a5a04a570aa5604a5500a5300a4f00a4b00a4700a4301a3f01a3e01a3b01a3701a3301a320795f0295b02957029530094f0094b00947009430193f0193e0193b0193701933019320492f0292b02927029230785f0a85b0a857078530084f0084b00847008430183f0183b01837018330482f0482b04827048239301f1381b920171381300d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5304b6f04b6d04b6b04b6a04b670ab6604b6500b5f00b5b00b5700b5301b4f01b4e01b4b01b4701b4301b4204a6f0aa6e04a6d00a5f00a5e00a5b00a5a00a5700a5600a5300a5201a4f01a4e01a4b01a4a01a4701a4601a4301a4204a3f04a3e04a3d0796f0a96b0a967079630095f0095b00957009530194f0194b01947019430493f0493b04937049330492f0492d0492b03929049271292504923039210286f0286b02867028630085f0085d0085b0085702855008530184f0184e0284d0283f0283b02837028330282f0282d0282b0282a02829028280282704826028259102402823028210281f0281b028170281303d6f03d6e03d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5101b6f01b6b01b6701b6301b5f01b5d01b5b01b5901b5701b5501b5301b5100b4f00b4b00b4700b4307a6f0aa6b0aa6707a6306a5f0aa5d0aa5b04a590aa5711a5506a5304a5100a4f00a4b00a4700a4301a3f01a3b01a3701a330396b0a96a03969069670a9660396303961069570a9560d9550094f0094b00947009430193f0193e0193b0193701933019320692f0392b06927039230286f0286d0286b0286702865028630285f0285d0285b02859028570285502853028510084f0084d0084b0084702845008430183f0183e0283d0282f0282b02827028230281f0281b028170281300c5f00c5b09c5700c5301b5f01b5b01b5701b5301b4f01b4b01b4701b430aa5f09a5b09a570aa530ba4f13a4b0ba4713a4301a3f01a3b01a3701a330395f0095b03957039530094f0394b00947009430193f0193b01937019330392f0392b03927039230285f0285b02857028530284f0284d0284b0284702845028430183f0183e0283d0282f0282b02827028230281f0281b028170281300d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c530ab6f09b6b09b670ab6300b5f00b5b00b5700b5301b4f01b4b01b4701b4303a6f0aa6e03a6d03a6703a6503a6303a6200a5f00a5b00a5a00a5700a5600a5301a4f01a4b01a4701a4303a3f03a3b03a3703a33039670d966039650095f0095e0095d0095c0095b0095a0095700956039558e15400953009520194f0194e0194b0194a019470194601943019420393f0493e0393b0393a039371193603933039320392f0392e0392d0286f0286b02867028630085f0085d0085b0085702855008530184f0184e0284d0283f0283b02837028330282f0282d0282b0282702825028230281f0281d0281b028190281702815028130281103d6f03d6e03d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5301b6f01b6d01b6b01b6901b6701b6501b6301b6101b5f01b5b01b5701b5300b4f00b4b00b4700b430da6f11a6d06a6b04a6906a670da650da6304a610aa5f09a5b09a570aa5300a4f00a4b00a4700a4301a3f01a3b01a3701a330696f0a96e0a96d0695f0a95e0395b03959039530a952039510094f0094b0094a0094700946009430193f0193b01937019330692f0392b06927039230286f0286d0286b02869028670286502863028610285f0285d0285b0285702855028530084f0084d0084b0084702845008430183f0183e0283d0282f0282b02827028230281f0281d0281b02817028150281300c5f00c5b00c5700c5301b5f01b5b01b5701b5300b4f00b4b00b4700b4307a5f0aa5b0aa5707a5300a4f00a4b00a4700a4301a3f01a3b01a3701a330395f0395d0395b0395a039570a95603955009530094f0094b00947009430193f0193e0193b0193701933019320392f0392b03927039230785f0285b02857028530084f0084b00847008430183f0183e0183b0183701833018321082f0b82b0b827108230381f0281b028170281300d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5307b6f0ab6b0ab6707b6300b5f00b5b00b5700b5301b4f01b4b01b4701b4303a6f03a6d03a6b03a6a03a670aa6603a6500a5f00a5b00a5700a5301a4f01a4e01a4b01a4701a4301a4203a3f03a3b03a3703a330396f0a96e0396d0095f0095e0095b0095a009570095600953009520194f0194e0194b0194a019470194601943019420393f0493e0393b0393a039371193603933039320392f0392e0392d0286f0286b02867028630085f0085d0085b0085702855008530184f0184e0284d0283f0283b02837028330282f0282b02827028230281f0281d0281b0281a02819028180281703816028158b014028130281100d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5304b6f04b6b04b6704b6300b5f00b5b00b5700b5301b4f01b4b01b4701b4304a6f0aa6e04a6b04a6a04a670da6604a6304a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5201a4f01a4e01a4b01a4a01a4701a4601a4301a4203a3f03a3e03a3d0696f0396b06967039630095f0095b00957009530194f0194e0194b0194701943019420393b0493a03939049370493603933039310492704926119250286f0286b02867028630085f0085d0085b0085702855008530184f0184e0284d0283f0283d0283b0283702835028330282f0282d0282b02829028270282502823028210281f0281b028170281300d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5308b6f04b6b08b6704b6300b5f00b5b00b5700b5301b4f01b4e01b4b01b4701b4301b4203a6f03a6b03a6703a6300a5f00a5b00a5a00a5700a5600a5301a4f01a4b01a4701a4303a3f04a3e03a3d03a3703a3503a3303a320396f0a96e0396b0396a039670d96603963039620095f0095e0095b0095a009570095600953009520194f0194e0194b0194a019470194601943019420393711936039350392f0392e0392d0286f0286b02867028630085f0085d0085b0085702855008530184f0184e0284d0283f0283b02837028330282f0282d0282b0282702825028230281f0281d0281b02819028170281502813028118546c00c6008b6c01b600696c019608406c0286000a5c8225404a4c03a440392804924028288102400c5f00c5b00c5700c5308b5f04b5b08b5704b5300b4f00b4b00b4700b438725f8625b832578025300a4f00a4b00a4700a4301a3f03a3b01a3701a330695f0395b06957039530094f0094b0094a0094700946009430493f0493e0393b03939009370393304932039310492f0192b01927019230285f0285b02857028530084f0084d0084b0084702845008430283f0283d0283b0283702835028330282f0282d0282b0282702825028230281f0281d0281b028170281502813 18 262143 7 127 11 2047 20 1048575
def cc_42_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc500e1e170e038681c085dbc92dd035aa892b5c54822a0112068900438221c010d8183c641c060611030078922edb156407866348f16c704ed025830b4f04e1805440005 0x583c0594c0482c03828be024038200593c0493c05a4c10a440594c03928bc1240483cb80340482c03828bb0240382003d6e03d6d00c6d00c6900c6500c6101b6d01b6901b6501b6101b5d01b5505a6d05a6905a6505a6105a5d05a5500a4a00a4601a3e02a3d0896d0496908965049610386d03869038650386103859038510084a008460382d038251093400b5a00b5601b4e02b4d07a6e09a6a08a6607a6200a5e00a5a00a5600a5201a4e01a4a01a4601a4205a3e05a3a05a3604a320896eb81620095a009560194a019460593a059360392e0392d0085a008560383d038350382d038290382503821038190381100d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5305b6f05b6b05b6705b6300b5f00b5b00b5a00b5700b5600b5301b4f01b4e02b4d0ba6fbd26b0ba67ba26300a5f00a5b00a5700a5301a4f01a4b01a4701a4305a3f05a3b05a3705a330396f0396b03967039630095f0095b0095a0095700956009530194f0194e0194b0194701943019420393f0593e0393d0593c039370393503933039320392f0392b03927039230386f0a86e0386b0386a03867b906603863038620085f0085e0085b0085a008570085600853008520184f0184e0184b0184a018470184601843018420383705836038350382f0482e0382b0382a03827b702603823038220381f0381e0381d05b6d05b6501b4e02b4d06a6606a6500a5e00a5a00a5600a5201a4e01a4a01a4601a4205a3e03a3a05a3605a320593d109350892d0492908925049210686d068650085a008560582d03829058250382106c6cb446806c6407c6005a6810a64ab25c04a50b215c0495806954049500593c109340ba34b057c00d7006c7c08c7806c74af47005a780ba740894c049400687c0387004a30ad15c0495806954049500593c10934038180681405b6a10b6601b4e02b4d07a6e08a6a09a6607a6200a5e00a5a00a5600a5201a4e01a4a01a4601a4204a3e03a3a05a3605a32ab16a089660194e019420593a0593606926069250085a008560582d0382905825038210681d0681500d6f00d6b00d6700d6306c6f0ac6e10c6bb546a06c6710c6610c630ac6200c5f00c5e00c5b00c5a00c5700c5600c5300c5201b6f01b6b01b6701b6300b5f00b5b00b5700b5301b4f01b4d01b4b01b4901b4701b4501b4301b4105a6f05a6b05a6a05a6710a6605a6300a5f00a5b00a5700a5303a4f03a4e03a4d01a3f01a3e02a3db316fb116bae167ac1630095f0095b00957009531094faa14d0694b04949069471094510943049410193f0193b01937019330592f0592d0592b0592710925059230686f0386b06867038630085f0085b0085a0085700856008530584f0584e0584d0183f0183e0183b0183701833018320582f0582e0382b038290382305822038210681f0381b068170381304d6e04d6d09c6e00c6d14c6c00c6900c6500c6200c6100c6001b6d01b6901b6501b6110a6d05a6909a6505a6101a3e02a3d0496d03969049650396104959049510686d0386906865038610685d0685500d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5310b6f05b6b10b6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d04a6f04a6b04a6704a6300a5f00a5b00a5700a5301a4f01a4b01a4701a4304a3f04a3b04a3704a330496f0a96e0496b0496a04967a816604963049620095f0095e0095b0095a009570095600953009520194f0194e0194b0194a019470194601943019420493f0593e0493b0493a049371093604933049320392f0392e0392d0686f0386b06867038630085f0085b00857008530184f0184e0184b0184701843018420583f0383b06837038330382b0482a03829048270482603823038210481704816a501503d6e03d6d00c6d00c6900c6500c6101b6d01b6901b6501b6110a6d05a6909a6505a6101a3e02a3d0896d0496906965049610895d089550386d03869038650386103859038510084a0084601b4e02b4d06a6e09a6a06a6607a6200a5e00a5a00a5600a5201a4e01a4a01a4601a4205a3e10a3a06a3605a320092e0092d0085a008560482e0382d0481e00819038120381100d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5310b6f05b6b10b6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d08a6f04a6b08a6704a6300a5f00a5b00a5700a5301a4f01a4e01a4b01a4701a4301a4205a3f04a3b08a3704a330396f0396b03967039630095f0095b0095a0095700956009530194f0194b01947019430393f0393b03937039330392f0492e0392d039270392503923039220386f0a86e0386b0386a03867a606603863038620085f0085e0085b0085a008570085600853008520184f0184e0184b0184a018470184601843018420383f0583e0383b0383a0383710836038330383203827a5026038250381f0381e0381d06b7c06b740793c01b4e02b4d08a6d08a6506966069650095e0095a00956009520194e0194a01946019420593e0993a10936059320492e0392a03926049220686d068650085a008560481d03819048150381102a3a02a3902a3606a310084a0084606d6e09d6d06c6e00c6d14c6c00c6900c6500c6200c6100c6001b6e01b6d01b6c01b6901b6506b6201b61a136006a6e10a6d10a6c05a6906a6506a6205a6105a6001a3e02a3d0696e0896d0686e0686d0084a0084606b7c06b740594c109440993c 17 131071 7 127 11 2047 20 1048575
def cc_42_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc659b0920be08ac566ade6eb780ade029a3ba66069686a1a8251ea8c70220a27afa9dba06a39998a058bb151a247b99109c3ccece2222b5a8ab8326e8099051999846400d488006a 0x4d6f04d6e04d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5101b6f01b6b01b6701b6301b5f01b5d01b5b01b5901b5701b5501b5301b5100b4f00b4b00b4700b4307a6f05a6b0aa6705a6307a5f0aa5d05a5b05a590aa5710a5505a5305a5100a4f00a4b00a4700a4301a3f01a3e02a3d0496b0a96a04969089670a9660496304961089570a956dd1550094f0094b00947009430193f0193e0193b0193701933019320592f0492b08927049230786f0a86b0a867078630785f0a85d0a85b038590a857df05507853038510084f0084b00847008430183f0183b01837018330582f0b82bb3027058230481f0881b088170481300d6e00d6d08c6e00c6d14c6c00c6900c6500c6200c6100c6001b6d01b6901b6501b6110a6d05a6908a6505a6101a3e02a3d0796e0496d0795e0095904952049510094a009460686d03869068650386101b4e02b4d0396e0996a06966039620095e0095a00956009520194e0194a01946019420593e1093a06936059320492e0392a03926049220986a068660085a008560184e018420583e058320482e048220481e0481d00d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c530ab6f05b6b09b6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d04a6f0aa6e04a6d04a6704a6504a6304a6200a5f00a5b00a5a00a5700a5600a5301a4f01a4b01a4701a4304a3f04a3b04a3704a3304967dd166049650095f0095e0095b0095a009570095600953009520194f0194e0194b0194a019470194601943019420493f0593e0493b0493a049371093604933049320492f0492e0492d0a86f0986b098670a8630085f0085b00857008530184f0184b01847018430583fbd03bb1037058330482f0482b04827048230481f0481d0481b0381904817dc015048130381104d6e04d6d00c6e00c6d00c6c01b6d01b6901b6501b61d626d05a6908a6505a6101a3e02a3d0896e0896d0895e0495909952049510894e009420b86d08869088650b86100c5f04c5b00c5700c5301b5f01b5b01b5701b5301b4f01b4b01b4701b430aa5f05a5b09a5705a53d924f05a4b16a4705a4301a3f01a3e02a3d0895f0495b00957049530894f0094b00947009430193f0193b01937019330592f0492b08927049230a85f0985b098570a853d804f0b84b168470b8430183f0183b01837018330582f0b82bb0027058230481f0881b088170481302a3c05d7cd647c00c7005a7808a7402a3c04d6d03d6904d6503d6100c6d00c6900c6500c6101b6d01b6901b6501b6106a6d05a690ba6505a6101a3e02a3d0696d03969089650396106866068650985a068560183e018320b82a068260881a0681604d6f04d6e04d6d00c6fda46e00c6dd746c00c6b00c6900c6700c6500c6300c6200c6100c6000c5f00c5b00c5700c5301b6f01b6d01b6b01b6901b6701b6501b6301b6101b5f01b5b01b5701b5300b4f00b4b00b4700b43d526f10a6d05a6b05a6908a6710a6505a6305a610aa5f05a5b09a5705a5300a4f00a4b00a4700a4301a3f01a3e02a3d0896f0a96e0a96d0895f0a95e0495b04959049530a952049510094f0094b0094a0094700946009430193f0193b01937019330592f0492b08927049230b86fd406d0886b0386908867a00650b863038610a85f0985b098570a8530084f0084b00847008430183f0183b01837018330582f0b82bae027058230481f0881b088170481300c5f00c5b00c5700c5307b5f05b5b0ab5707b5300b4f00b4b00b4700b4301a5f01a5b01a5701a5300a4f00a4b00a4700a4301a3f01a3b01a3901a3701a3301a310495f0495b04957009530094f0094b00947009430493f0493b04937049330192f0192e0192b0192701923019220785f0a85b0a857078530084f0084b00847008431083f1083b10837108330182f0182b01827018230481f0481b048170481301b4e02b4d0696e0396a03966079620095e0095a00956009520194e0194a01946019420593e1093a06936059320492e0392a03926049220686e078620085a008560184a01846bc03a068360482e048220481e0481d00d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5307b6f05b6b0ab6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d04a6f04a6d04a6b04a6a04a670aa6604a6500a5f00a5b00a5700a5301a4f01a4e01a4b01a4701a4301a4204a3f04a3b04a3704a330496f0a96e0496d0095f0095e0095b0095a009570095600953009520194f0194e0194b0194a019470194601943019420493f0593e0493d0593c0493b0493a049371093604935d213404933049320492f0492e0492d0786f0a86b0a867078630085f0085b00857008530184f0184b01847018430583fba03bac037058330482f0482b04827048230481f0481d0481b0381904817d1015048130381104d6e04d6d00c6d00c6900c6500c6101b6d01b6901b6501b6101b5d01b5505a6d05a6905a6505a6105a5d05a5501a3e02a3d0496d04969049650496104959049510492d049250686d03869068650386100d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5305b6f05b6b05b6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d04a6f04a6b04a6704a6300a5f00a5b00a5700a5301a4f01a4e01a4b01a4701a4301a4204a3f05a3e04a3d04a3704a3504a3304a320496f0a96e0496b0496a04967cf16604963049620095f0095e0095b0095a009570095600953009520194f0194e0194b0194a019470194601943019420493705936049350492f0492e0492d1086f1086b10867108630085f0085b00857008530184f0184b01847018430583f0583b05837058330482f0482b04827048230481f0481d0481b038190481710815048130381105b6d05b6500b5a00b5601b4e02b4d08a6608a6500a5e00a5a00a5600a5201a4e01a4a01a4601a4205a3e04a3a05a3605a320896d089650592d0492905925049210583d108350682d03829068250382100d6f00d6b00d6700d6308c6f0ac6e10c6bcd46a08c6710c6610c630ac6200c5f00c5e00c5b00c5a00c5700c5600c5300c5201b6f01b6b01b6701b6300b5f00b5b00b5700b5301b4f01b4d01b4b01b4901b4701b4501b4301b4105a6f05a6b05a6a05a6710a6605a6300a5f00a5b00a5a00a5700a5600a5304a4f04a4e04a4d01a3f01a3e02a3d0896f0496b08967049630095f0095b00957009530594f0594e0594d0193f0193e0193b0193701933019320592f0592e0492b049290492305922049211086f0b86b108670b8630085f0085b00857008530b84f1084d0884b0384908847108450b843038410183f0183b01837018330582f0582d0582b0582710825058230481f0881b088170481304d6d03d6904d6503d6100c6d00c6900c6500c6101b6d01b6901b6501b6110a6d05a6908a6505a6101a3e02a3d0696e0696d0795e079520094a009460193e019320592e059220686d0386906865038610681d0681503d6f03d6e03d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5101b6f01b6b01b6701b6301b5f01b5d01b5b01b5901b5701b5501b5301b5100b4f00b4b00b4700b4307a6f05a6b0aa6705a6306a5f0aa5d05a5b05a590aa5710a5505a5305a5100a4f00a4b00a4700a4301a3f01a3e02a3d0796f0a96b0a967079630695f0a95d0a95b049590a957cb15506953049510094f0094b00947009430193f0193b01937019330592f1092b10927059230386b0a86a03869068670a8660386303861068570a856c90550084f0084b00847008430183f0183e0183b0183701833018320582f0382b06827038230681f0381b068170381300d6e00d6d00c6d00c6900c6500c6101b6d01b6901b6501b6110a6d05a6906a6505a6101a3e02a3d0896d0496906965049610686e0386d0685e0085903852038510084a0084600c5f00c5b09c5700c5301b5f01b5b01b5701b5301b4f01b4b01b4701b430aa5f05a5b09a5705a5310a4f05a4b10a4705a4301a3f01a3e02a3d0a95f0995b099570a9530b94f1a94b0b947169430193f0193b01937019330592f1092b0b927059230385f0085b03857038530084f0384b00847008430183f0183b01837018330382f0382b03827038230381f0381b038170381301b4e02b4d04a6e09a6a06a6604a6200a5e00a5a00a5600a5201a4e01a4a01a4601a4205a3e10a3a08a3605a320996a089660194e019420593e059320392e0392d0085a008560382d038290382503821038190381100d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c530ab6f05b6b09b6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d0aa6f09a6b09a670aa6300a5f00a5b00a5700a5301a4f01a4b01a4701a4305a3f10a3b0ba3705a330396f0a96e0396d039670396503963039620095f0095b0095a0095700956009530194f0194b01947019430393f0393b03937039330392f0392b039270392303867c9066038650085f0085e0085d0085c0085b0085a008570085603855c805400853008520184f0184e0184b0184a018470184601843018420383f0583e0383b0383a038371083603833038320382f0482e0382b0382a03827c702603823038220381f0381e0381d04d7c069780697404d6e03d6a03d6604d6200c5d00c5900c5500c5101b5d01b5901b5501b5108a5d05a5910a5505a5101a3e02a3d0996a0896606956069550193e019320685d0385906855038510084a008460681d0681504a7806a740897c0593c1093403d6f03d6e03d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5301b6f01b6d01b6b01b6901b6701b6501b6301b6101b5f01b5b01b5701b5300b4f00b4b00b4700b4310a6f10a6d05a6b05a6906a6710a6505a6305a610aa5f05a5b09a5705a5300a4f00a4b00a4700a4301a3f01a3e02a3dc516fc416d0696b0496906967a0165c3163049610a95f0995b099570a9530094f0094b00947009430193f0193b01937019330592f1092b10927059230686f0a86e0a86d0685f0a85e0385b03859038530a852038510084f0084b0084a0084700846008430183f0183b01837018330582f0382b06827038230681f0381b068170381300c5f00c5b00c5700c5307b5f05b5b0ab5707b5300b4f00b4b00b4700b4301a5f01a5b01a5701a5300a4f00a4b00a4700a4301a3f01a3b01a3901a3701a3301a310795f0a95b0a957079530094f0094b00947009430b93f1093b0b937109330192f0192b01927019230385f0385b03857008530084f0084b00847008430383f0383b03837038330182f0182e0182b0182701823018220381f0381b038170381301b4e02b4d06a6e04a6a04a6607a6200a5e00a5a00a5600a5201a4e01a4a01a4601a4205a3e10a3a08a3605a320796e079620095a009560194a019461093a089360392e0392d0382d038290382503821038190381100d6f00d6b00d6700d6301c6f01c6b01c6701c6300c5f00c5b00c5700c5307b6f05b6b0ab6705b6300b5f00b5b00b5700b5301b4f01b4e02b4d07a6f0aa6b0aa6707a6300a5f00a5b00a5700a5301a4f01a4b01a4701a4305a3f10a3b0ba3705a330396f0396d0396b0396a039670a966039650095f0095b00957009530194f0194e0194b0194701943019420393f0393b03937039330392f0392b03927039230386f0a86e0386d0085f0085e0085b0085a008570085600853008520184f0184e0184b0184a018470184601843018420383f0583e0383d0583c0383b0383a038371083603835c103403833038320382f0482e0382b0382a03827c002603823038220381f0381e0381d 18 262143 7 127 11 2047 20 1048575
def cc_42_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x80d94fe271f214be4007be14f28a9d02a369ed661e4bcbf1636c29ad850b5495f7115ec1eff8387b065f60cbc0193093250263824a93c126581f4b02fbdc5652079e60b67a1249008b800022 0xb9f805cfa00d7d006bc8035d401ae201c7d02e3c8071d60a8e205b7e035be81adf00b6f405b7902dbc016dd80b6ea05b7402db9046dc6066e007b6e04db5026d980f6c400b5e005ad002d58016a411b4e00da5006d19fe68408a7d0253c8169d4094e203a3e01d1e81a5f4072f20597501cb8802568012ac0493e0249e8124b8072520492201c908161f8050fa0586e0143480a188050c20085a0042b016138050840283d0141d00a0e405070058360141a8160d0050620282a02c1300a0680b02c10b59035a8812974094aa10a3e0251900e5a8132cc0695601caa802534012940094601ca2be85102127c039320249700e4b40b07c02832014150120980503a0281a01c0b00a0540b02803d6e016b500b59805ac400c5d0062c803154018a201b5d085ac806d54216a204a5d0252c812954094a210a3e0251900e574072b20395501ca88424f8072640586e01431016178050ba028590142a80a148050a202850004250021180b07c028320141501209805034038160852481a9040929a04945084970124880b05c028220140d01205805adc02d6d7da368171a40b8ca15c6100db6816da4036ca10b61025368129a4094ca04a610851f0128c80b2dc0396d7d0b600e5a4072ca0396201cb080e5802127c0393201c950124980b0dc0286d02c2f00a164050a402851014250161180b07c028320141501209805034038160173f00b9f401afa00d79006ba8035c4038fa05c7900e3a8431c4096fa04b79025ba812dc42169c04b4202d3f00e9f5fa4f803a7901d3a80e9c8074e203a700852700e9080747a03a3a0251b00e8d40b2fc0397d7e0be00e5e8072f20397802cbb00e5d40b2e80397201cb880e5c00f2dc0396a04cb300e588012bc0095d004ae002568012ac039557c8aa0025482129c0194a00ca300e5080927c0393d01c9700e4b40b0fc0287d02c3700a1a4050c4028610042d0021580b09c028420141d0120d805054038260140e80a068050320281801c0b00a0540b02802811016b780b5b805ada00c6f006368031ac018d200c670063280318c018c200c5f0062d80315c018a601b6f00db6816dac0b6d201b6700db2816d8e546c201b5f04dad806d5e526a600b4f005a5802d1c0168605a6f931368169ac094d205a6702d3281698c094c32425f04d2d82695e464a600a4f0052580291c014872223f00d1d8068de384660596f8a8b68165ac072d20596702cb281658c072c31415f04cad82655e262a60094f004a580251c012871213f00c9d8064de162670912f83895bf849df02460286f02c3700a1b4050be0585e0142d80a164050a6028520142880213c010960084a00423802118010860283f02c1f0060ec0306e028330141900a0bc050560282a01413816098050460281f0140d80a0680502e05816014098175bc0badc05d6d006378031ac018ce00c630062f803174018b600c590062b803154018a600c5100db7806dac036d201b6700db1806d84036be01b5d00dad806d64036ae01b5500da9806d440169e00b4b005a3802d0c0f4de07a6b03d3381e98c0f4be07a5d03d2d8129640f4ae08a5503d298129440149e00a4b0052380290c0347e01a3b00d1b8068cc0f2de0796b03cb381e58c0f2be0695d03cad80e5640f2ae0695503ca980e5440129e0094b004a380250c0327e0193b00c9b8064cc2125e1092b0849384248c050de0286d0143580a1a8050ce058660143280618c030be0185d0142d80a168050b20185700c2b006154030a80185300c2880213c0109600847004218020fc0107c0183b00c1b8060cc030640282f0141580a09c050460281f0140d80a05c0502605d6f02eb70175b4018de09c6e006368531b0018d600c6900633803194018c600c6200630803180018be00c5b0062b80314c036de01b6d00db5806da4036ce01b6500db1806d84036be01b5b00dac806d5c036a601b51005a7802d2c0168e00b4304d378229b4134d604a6904d33822994134c604a6104d2f82696c134ae09a530052780292c0148e00a4300d1f8068ec0346e01a3304cb781a5b4132d60396904cb381a594132c60396104caf82656c132ae09953004a780252c0128e0094300c9f8064ec0326e01933084978424ac2124e1092300c378061b8030da0186c00c358061a4030ce018650143180a188050c20285f02c2f00a174030b6028570142a80a14c050a40084f004258021280108e00846004218020fc0107c0183b00c1b8060cc030640282f0141580a0a80504e058260141180a07c050360281a0140b8160580502604e7e0273e8035b401ad200d65006b08071b4038d201c6500e3081edf80b6f409b7602db901edb80b6da07b6c02db5016da40b6d00ab6602db2842d900b6c405b6102db0002d78016b400b56005a9006d380569a0aa7a0253c82a9d8094e20aa6606d328069380348405a3d0251c8228d4094620a96d01cb484a594072c20593d01c9c84e4d4072620587e0143d0161d8050e40586e014368161b0050d40286901434016198050ca058640143100a184050c00085e0042d002158010a40184a00c248061180308402841014200060d80306a0482e01415016098050440581e0140d0160580502407c7e02e3d0271d80b8e400c6e00635003198018c401c5e0162e82adf8096fa04b75025b9002da8016cc04b4d025a4812d14096820da760253a8029b8014d400a6600531006978034b401a5600d290169380949a05a4c025250129240949005a46025228429100948404a41025200128f80947a0594d01ca4bac514072820492d01c9484a494072420587e0143d0161d8050e40086e00435002198010c40185a00c2c806158030a402851014280061180308a0483e0141d0120d8050640482e014168120b00505402829014140120980504a058240141100a084050400581e0140d0160580502407b6e02db5026d980b6c41bb5e02dad05ad580b6a401b4e015a68168f40947208a35025188164f4072721393501c988161b8050d40586601431016178050b40585601429006128030920184600c2100a104050800183600c1a8120b80505405826014110160780503405816014090139f809cfa0dd7e006bebc95f001af200d75006b90035c401ae001c7d00e3c8071d4038e20db7e02dbe842df00b6f405b7902dbc022dd80b6ea08b7402db9016dc40b6e007b6e02db5026d980b6c400b5e005ad002d58016a401b4e015a682a9f8154fa0aa6e0253482a988094c200a5a0052b0168f40947208a350251884a5f4072f20d97501cb88164f4072721393501c988161f8050fa0587c0143d00a1e4050f0058760143a8161d0050e402871014380161b8050d40586601431002178010b40085600429006128030920184600c2100a104050800183600c1a8120b805054058260141101607805034058160140901f1f80b8f409c7602e390031b8018d400c6600631007178058ba04b7d025bd02add8096ea01b5e00da9012d340969204b45025a082a9f8094fa00a6e00535002998014c401a5e00d2d006958034a405a4e025268169300949404a49025240169180948a10a44025210129040948004a3e0251e81653407292e914501ca08124b4072521292501c908161f8050f405876014390021b8010d40086600431006168030b20185600c2900a144050a00184600c228120f80507404836014190120b80505a0482c0141500a0a40505004826014128160900504402821014100160780503405816014090035bc01ad600d67006b18231bc0f8dc08c6b04e3502319c118cc08c6303e3100317c018bc00c5b0062d00315c018ac00c5300629006dbc036d601b6700db1802d7c016b600b57005a9806d3c0369a01b4b00da4806d1c0368a01b4300da08229bc094d608a670253180297c014b600a570052981693c0b49c05a4d00d1f8068f80347601a3700d198068c8172de0b96b05cb382e58c012be0095b004ab80254c1129e0694d044a580e5241128e06945044a180e5040327e0193b00c9b8064cc0925e0892b0449381248c050de0286b0143500a19c0b0cc028630042f80216c010b4008570042b00214c0309e0184e00c26806130030960184900c238061140508602842014208020fc0107c0183b00c1b8060cc030640282f0241700a0b403056028270141280a08c050440281f0140d80a0680502e058160140980f9f807cfa00d6d006b480359401ac201c6d00e34807194038c207b7e02dbd026dd80b6e406b6e02db681adb00b6d405b6902db402ad980b6ca10b6402db1016d840b6c000b5e005ad002d58016a401b4e015a682a9b4094d211a65025308168f4094720ba350251882a5e8072f20a97601cb882a5981b2ca0194e00ca10164f4072720693501c988161f8050f405876014390161b8050da0586c0143500a1a4050d00586601432816190050c40286101430002178010b40085600429006128030920184600c2100a104050800183600c1a8160b805054058260141100e07805034058160140900f9f807cfa00d7d006bc8035d401ae201c7d00e3c8071d4038e20db7e02dbe842df00b6f405b7902dbc01add80b6ea06b7402db9016dc40b6e007b6e02db5026d980b6c400b5e005ad002d58016a401b4e015a68469f4094f20da75025388168f4094720ba350251882a5f8152fa0a96e01cb482a588072c20095a004ab0164f4072720693501c988161f8050fa0587c0143d00a1e4050f0058760143a8161d0050e402871014380161b8050d40586601431002178010b40085600429006128030920184600c2100a104050800183600c1a8160b805054058260141100e078050340581601409022d70096a0ec25c0252c01a950094a00185c014140160900b078ea25c0252c01a950094a003928034920061700505005824006b78035ac01ace00d630363781b1b80d8d609c6a0363381b1980d8c607c620062f803178018b600c5a0062b803158018a600c5200db7806dac036ce01b63005af802d6c016ae00b5300da7806d340369601b4900da3806d140368601b4109d37bac9ac274cee92630052f80296c014ae00a53035278229340d49604a490352381a9140d48604a4100d1f8068ec0346e01a33034b780e5ac0d2ce03963004af80256c012b400957004ab00254c0b29e0594e02ca68064fc0327c0193b00c9b8064cc032640692f01c9581a49c072460286f0143580a1a8050ce058660143180217c010b6008570042980613c0309c0184d00c2600612c030920184700c2280a10c05084028410041f8020f8030760183700c198060c80505e0282b0141500a09c0b04c028230140f80e0780503a0181b0140b80a05405026028120863f0171e8218ec05c72006370031a8018cc00c6200e2f00b1740969a04b49025a2812d04154fc04a7a06d3b0129c8014dc00a6a00533002988034bc01a5a00d2b0069480b49c04a4d02d260129280949204a4802d230129141748804a42025208129000747c03a3d00caf0065480b29a03949034a280e50409274039390249b00e4c40924c1092502c3f00a1e80b0ec02872004370021a8010cc0086200c2d006164030ac018520142880a1400308c018450241f00a0e80906c028320241700a0b4090580282a0141480a0a00904c0282502c1200a088050420282001c0f00a0680b02c028120863f0171e8218ec05c72006370031a8018cc00c6200e2f00b174156fc0db7a06dbb02adc8016dc00b6a005b3002d88036bc01b5a00dab006d480b69c05b4d02da6016d282169210b4802da301ad140d68805b4202da0816d000b49a04a49045228129040747c03a3d004b50025980b29a03949034a280e5040927c0493d0249700e4a4092440392102c3f00a1e80b0ec02872004370021a8010cc0086200c2d006164030ac018520142880a1400308c0184502c1f00a0f40b0780283a0141c80a0e00b06c0283502c1a00a0c805062028300241700a0a80b04c0282201c0f00a0680b02c02812006b78035ac01ace00d6300e378071ac038ce01c630062f80316c018ae00c5302db7bd8db80b6d605b6a02db3bd4d980b6c605b62005af802d78016b600b5a005ab802d58016a600b5200da7806d380569af426f79935bc499de04c600a5f0052d80295c014a601a4f00d2580691c0348605a3f02d1e8168ec0947205a377791a8168cc09462ee16f084b5bb459c212c60095f004ad80255c012a60194f00ca580651c032860593f02c9e8164ec07272059377409a8164cc07262e712f08495b9849c212460286f02c3700a1ac050d40286702c3300a18c050c40085f0042f00216c010b4008570042b00214c010a40184b00c250061240308e0184600c21806108050820284000c1b8060d80306a0282f02c1700a0ac050540282702c1300a08c050440281f02c0f00a06c050340281702c0b00a04c0502405d6e026b50135980bac400c5d0062c803154018a201b5d00dac806d54036a205a6a055330169740b4b205a55025288068f80547a0796e03cb101e5780f2ba0094a004a30064e80326c0592a02c9301a174070b20685501c288220641702205d6f02eb70175b4018de00c6b0063380318c018be00c5d0062d803164018ae00c5500629803144036de01b6b00db4806d9c036c601b6100daf806d74036b601b5900dab806d54036a601b51005a7802d2c0168e00b4302d358169a80b4d205a670553301698c0b4c205a570552b0169540149e00a4b0052380290c0347e01a3e0151e81e5bc152d60a96703cb181e57c152ba0a95b024ac82a55dc82aa07953024a880253c0129600947004a18064fc032760193700c998164bc0b2560592702c9181e1bc150d60a86703c3181e17c150ba0a85b01c2c82a15c210aa0785301c2880213c0109600847004218060fc030760183700c198160bc0b0560582702c1184207c21036108170840980317c0b8b600c5700629806d7c036b601b5700da9806d3c0369601b4700da181697c0b4b600a5702d2981693c0149600a47005218068fc0347c02a3d054af82656c132ae0a9530e4a785a52c2d28e1c94300c9f8064ec0326e0193302c978164b40b256059270849281648c150be0985b04c2b82a14c2109e1084b0842384210c0307e0183b00c1b8060cc0b05e0582b02c1381608c2103e1081b0840b84204c0bada04d6902eb2813584018da00c6900632803184036da01b6900db2806d840b4da04a6902d328169840149400a4600d1f00a8f4112cc0896504cad0225580327c0193202c950164980d0da038690343280e1840b05a0b82505c0e8220540bade05d6e02eb68031bc218dc00c6d712360031ac018d200c670063280318c018c400c610063000317c018b600c5700629806dbc036da01b6b00db4806d9c036ca01b6300db0806d7c036b601b5900dab806d4c036a200b4f005a5802d1c0168605a6f055370169b40b4be0aa5e02d2d8169640b4a605a5202d2880293c0149600a4a005238029180148601a3f00d1f00a8f4212dee116d04cb58125a4132ce10965084b1812584152be0995b04cab82a54c0129e0094b004a380250c0327e0193b00c9b8064cc0b25e0592d02c9581649c2124a05923084378421b4130d60386904c33842194210c6038610542f82616c130ae0a8530042780212c0108e0084300c1f8060ec0306e0183302c178160b40b056058270841281608c2103e1081b0840b84204c09adc03d6a01eb3013588018ba00c590062a803144036ba01b5900daa806d44174ba05a590352a8169440347c02a3d044ae80e5640d2aa039510343701e1880d0bc0685d004250021180307c0183202c170160881103406816 19 524287 7 127 11 2047 21 2097151
def cc_42_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80f790636eb5b406d2106802340019f81cc86d7bd67a871cc179e93986dac40cb166580324116e488a5a4206175389844264c12c087a383c0209a90441022000b0c000b 0x9adc02d6a016b300b588018ba00c590062a803144036ba01b5900daa806d44034ba01a590252a8069440d2ba03959034aa80e544050ba028590142a80a144010940084600c1f0060c8050340581602eb701f5b4018da00c6500db4806d84094d204a618c0b68165940b0dc0286d02c2f00a164050a402851004250021180307c018320141501209805034058160173f00b9f401afa00d79006ba8035c4038fc01c7d00e3e0071e4038ea05c7200e38c811c00b6fc04b7d8f9be012de4096ea04b72025b8812dc0156dc04b62005ad002d580969a01b4a00da3006d140b4fc04a7d8f13e0129e8094f204a7802d3b0129d40b4e804a72025388129c00f4dc04a6d8e9360129a8134cc04a6504d32012988014bc00a5a0052b0029480349c04a4d00d1f0068f62c2fa0397902cba80e5c421272049310249680e4a42524a0392102c3f00a1f40b0dc028690143100a184010b40085600c2700610805074048360141680a0a805052028280241300a0940b048028210140d0160580d6d803b68085b201ad80072700693401db7026da8136cc03b62005af002d68016ac00b5200da701ad341147a04a390451a8128c4012b400956034a68065140b27a0193900c9a8064c40d25c1092200c270061080507a028390141a80a0c405054058260353600e9a0214c804a6001c9401a4900505005824024b6012da0116c91827c04d3a01a9b0094d117264025300124c009258039200141401609007ade03d6e016b580b5a805ace02d66016b180b588018de00c6b0063380318c018be00c5d0062d803164018ae00c5500629803144036de09b6b00db3c6cd8c036be01b5d035adc68d64036ae01b55035a981ad440169e00b4b005a3802d0c274de09a6b04d33c6498c0d4be06a5d0352d8129640d4ae08a55035298129440149e00a4b0052380290c2747e01a3b00d1bc588cc052de0396b04cb501a59c0d2cc0396302cab8165580b2aa0094f004a58025280128e00946004a181a4fc0d27c0193b00c9b80e4ce222640692f0349700e4ac0d24e039237e89100a1bc050d6008670143180a17c050ba0285b0142c80a15c050aa028530142880213c01096008470042180a0fc0b07c0183b00c1b80a0cc050640282f0141580a0a80504e058260141180a07c0503a0281b0140b80a0540502602e7e0173e8175f80fafa0ed7c01eb700f5b4018fa00c790063a8031c4018ba00c590062a803144036fa05b7900dba82adc4036da01b6500dae82ad64036aa07b5105d3e8129e40b4ea04a7103d2e812964234aa04a51014be80e5e40b2ea0397103cb500e5a40f2cc0396103cab0265541527c0a93202c3f00a1f40b0dc028690143100a1840b0bc0285d02c2e00a164050aa028520142880a140010940084602c1f00a0c805054058260140d01605805cfc02e7d006be8035e401aea00d7100e3e8171e4038ea0ac7105dbe812de40b6ea04b7101d3e80e9e4074ea02a7101d3680e9a80f4cc03a650552700e9080b2fc0397d094be01e5b8072da0095e004ad002558012a40a94e00ca5006518072840493e01c9d0464d8072640392e01c968161f8050fa0586e0143480a188050c20085a0042b016138050840283a02c1b00a0a80704c0281d0140d00a06405030038160140a8160500502202e7e0173e8035f401af200d75006b88071f4038f201c7500e38816df8216fa10b7c02dbd016de40b6f005b7602dba816dd00b6e406b71035b801edb8136d409b6603db1002d78016b400b56005a9006d380769a0ba7d0253c8169d4094e211a3d0251c8428d4094620597e034be81a5f0072f20597502cb900e5c4072e00a96e054b1002568012ac0194a00ca4806518072820193600c9a84a4b8212440587e0143e8161b8050d20286201430802168010ac0184e00c210160f80507a0583c0141c80a0d405064028310141800a0a80b04c0281a02c0b00f5b805ac400c5d0062a806d74036aa04a590252880e5a8132cc0695601caa802534012940094601ca2c345100327c0393d0249700e4880307c01832014150160980503a0281501eb700b5a805acc02d620062e803164018aa00c5100dae806d64036aa01b510452e812964114aa04a5100cae806564072aa01951004a50025182725c039220142e80a164050aa0285100c1f0060c8050540582602eb701f5b4036d201b6105d36816994072d20396102c3700a1b40b0bc028590142900a144010940084600c1f0060c805054058260140d00e0580305c018220140d01605805adc02d6d872368171a40b8ca18c6100db6806da4036ca01b6105d368129a40b4ca04a6102cb700e5b61a2d80396901cb280e588072c20396002c3700a1b40b0bc028590142900a144050940584600c1f0060c805054058260140d00e05805cfc02e7d006be8035e401aea00d7100e3e8071e4038ea01c7105dbe812de40b6ea04b7102d3f00e9f6224f803a7901d3a80e9c8074e203a700553700e988014b400a5601d268069280348c01a4509d1f00e8c80b2fc0397d880be00e5e8072f20397802cbb00e5d40b2e80397201cb880e5c00f2dc0396d878b600e5a8132cc0396504cb200e588012bc0095d004ae002568012ac03955860aa0025480329c0394d0249f00e4e82326c0393200c970064b40b0fc0287d02c3700a1a4050c4028610042d0021580309c018420141d0160d805054038260140e80a068050320281801c0b00a0540b02802811025a4022d101749804a4805d220129000d2980394002c2e00610005050058240173f00b9f401afa00d79006ba8035c4038fa05c7900e3ac291c4096fa04b79025ba812dc40b4fc04a7d05d3e0129e8094f204a7802d3b0129d40b4e804a72025388129c00f4dc04a6a04d33012988014bc00a5a0052b0029482749c01a4a00d230129080747c03a3d02cbf01a5f40d2f80397902cba8165c8072e203970094a704e50809274039390249b00e4c40924c1192502c3f00a1f40b0dc028690143100a184010b40085602c2700a10805074048360141680a0a805052028280241300a0940b048028210140d01605807adc02d6a016b300b588018ba00c590062a803144036ba10b5900daa842d440d4ba04a5902d2a8129442147c10a3201cae80e564072aa03951004a50025180925c039220142e80a164050aa0285102c1f00a0c805054058260173f00b9f401afa00d79006ba8035c4038fa05c7900e3a8431c4116fa04b7902dba812dc42169c10b4201d3e80e9e4074ea03a710052d0029580947c03a3d01d1a80e8c80b2fc0397d840be00e5e8072f20397802cbb00e5d40b2e80397201cb880e5c00f2dc0396a04cb300e588012bc0095a004ab0025482129c0194a00ca300e5082326c0393501c9700e4b40b0fc0287d02c3700a1a4050c4028610042d0021580b09c028420141d0160d805054038260140e80a068050320281801c0b00a0540b0280281100c14006d62046a006b4c831a401ad120068004a480452200e5200d2880585c00c2000a0e00b0680583c0353700a9a8054cc02a620052f002968014ac00a52821270069280348d002420251f00e8e80746c04a32004ad0025580927c049320249680e4a40924a0392102c3700a188010b40085602c2700a10805074058360141680a0a8050520582601412816090050420281a02c0b0169100308002a640052e076950074680492402c120071f2048e10127c02d3c0169d2004e007a6c04d3200a1000505005824 17 131071 7 127 11 2047 21 2097151
def cc_42_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xea40712833f956c67b5c0d9e22ce03620ab08156c32b6015a02ac815600ab0015604a78753a069511470784fdba8fdce0cd81e4f79a28a4d18648410fa90780818480018 0x2d6e016b68171742b8b33e45502e28806d74216b201b5502da8812974094b204a55025288428f8094640395d01cac80e554072a21093e01c9900e4a80924c0286a01434816198050c2058560142a8160f80506402e7e0173e8035b401ad200d65006b08071b4218d201c6502e30812db4096d204b65025b0842d380968403a6d01d3480e994074c210a4e01d2100e8f40747404a3601d1a81e5f8072f40997601cb90165b8072da0596c01cb500e5a4072d00596601cb2836590072c40396101cb0002578012ba0095c004ad002558072ab3d154004a9042538032940194601ca10124f80727a0392e01c9680a1e8050f20587601438816198050ca0584e0142100a07405034028190140c00e0580502a058140140880b5bc05adc02d6d006378031ac018ce00c630062f803174018b600c590062b803154018a600c5100db782adac036ce07b6300daf806d740b6b75235900dab806d540b6a605b51005a7802d2c0168e00b4303d378369ac1b4ce07a6302d2f8169740b4b604a5902d2bd409540b4a604a510052780292c0148e00a43a791f8068ec0346f4e23303cb78365ac1b2ce0796302caf8165740b2b60395902cabd285540b2a603951004a780252c0128e00943a489f8064ec0326f46133a2097d0c4ae7e24f3c1230143580a1a8050d20286702c3300a18c050c20285702c2b00a1540109e0084b0042380210c0507e0583e00c1d8060dc05066028320141780a0ac0504e028230140f80a06c0502e02813005a24e8d70096993824804522016170030800583c014184d08d0096a13834c025a0006960094a008a4402c2e006100030500582402c26006080038b005c50025a648494011479332309b0a60425000b0b80584c00c200060c2684793012402c260060c0016880584c0251c4c08d00b09801830025a44ccd10154f802a74005364c8992624b808a4c084944bc4900b0b80184001414016090016892d35c01da60425200d2880585c00c200160f00506003b4c0349e0424c00b0b80584c00c200060c001ade00d6b006b380358c038de01c6b04e3500719c038cc01c630062f80316c018ae00c5300db7806db8056d602b6a00db3806d98036c601b62005af802d78016b600b5a005ab802d58016a600b5200da7806d380b69a0aa6f04d3582699c154c600a5f0052d80295c014a601a4f00d258069240348e01a4390120ce48fc1147b3723b0251ccd48dc1146b2e2330251882a5bc132d609967054b180257c012b600957004a980653c032960194700ca1cb04fc0d27a1093b01c9ccac4dc0d26a1093301c98c284bc21257051270849180a1bc0b0dc0286b0043380a18c050c40085f0042d802168010ae008560042980613c0309c0284d02c2600612c0308e0184500c218061080507e0583e0141e8060ec030720183700c1a8060cc030640183100c1800a0bc050560282a01413816098050460281f0140d80a0680502e058160140980b9f805cfa00d7d006bc8035d401ae201c7d00e3c8071d4038e201c6d03e35007198038ca05b7e03dbe842df0036dc01b6d005af002d68016ac00b5200da701ed36504fa04a7902d3a8129c40f47a04a3908d1a8128c6362fa0397902cba80e5c40f27a039390949a80e4c40b0fc0287d02c3700a1a4050c4028610042d0021580309c0184202c1f00a0f40b0780283900c1a80a0c80506202830014150160980503405816045b6012da0216c807b600251c0228d0096dc09b6a04db3012d88016bc00b5a005ab002d480369c08b4d045268069140b47a01a3900d1a8068c40d27a039390349a80e4c4010b40085600c270061080507a028390141a80a0c40503405816026b78135b805ad602d6a016b380b59805ac602d62006378031ac018ce00c630062f803174018b600c590062b803154018a600c5100db7826dac036cf2836300daf806d74116b72735900dab806d54116a608b51005a7802d2c0168e00b43015378129ac134d408a670453301298c0b4ae05a5602d2a80293c0149600a47005218228fc1147c01a3b00d1b8128ce3e4640b96f04cb582659c172c60895f034ae82256c072b208957034aa82254c072a20094f004a580251c012860b93f00c9d8064dc172660492f0449582249c092460286f0143580219c050c60285f0142e80a16c050b2028570142a80a14c050a20084f004258021280108e008460042180a0fc0b07c0183b00c1b80a0cc050640282f0141680a0ac0504e028250141180a07c050360281a0140b8160580502607b6a03db302ad381568400a6e01535002998054c400a5e0052d002958014a40aa4e00d250069181548404a3e0151d00a8d8054640692d01c9481a494072420586e01431002168010ac0584e0142100a0e80b06c0282d0141500a0a40b04c028250241200a08405034058160173f00b9f40bafc07d7d92abe0135b809ada00c7d0063c8031d4018e200c5d0062c803154018a201b7d02dbc806dd4156e201b6d00db2806d74156b201b5503da880a9f4094f205a750253881e9a8094d207a660253081e958134aa0aa3e0551904e5f4072f20597501cb881e574072b21295501ca88161f8050fa0586e0143480a188050c20585e0142e816170050b2028550142900a144050a00084a004230160f8050640282a02c1300a0680b02c02e7e0173e8035f401af200d75006b88071f40b8f201c7505638812df4096f204b75015b8812db4096d407b66025b282ad380968405a7e0253e8329f00f4dc04a6d0052f002968014ac00a52055270069280348c04a420251f0128f6322fa0397902cba80e5c40925a039290949280e4840b0fc0287d02c3700a1a4050c4028610042d0021580b09c028420141d0120d80505a0282a0141480a0a00904c0282502c1200a08405034058160173f00b9f401afa00d79006ba8035c4038fa01c7900e3a8071c40b6fc11b7d0bdbe016de80b6f205b7802dbb016dd40b6e805b72045b8822dc00f6dc09b6a04db301ed88016bc00b5a005ab002d480369c04b4d02d3f0229f4114f804a7902d3a8169c8094e204a700553702a988014b400a5600d250069240348c04a4100d1b0068d4272fa0397902cba80e5c42327a039390949a80e4c4212521092102c3f00a1f40b0dc028690143100a184010b40085600c270061080b07c0283d02c1e00a0e40506a028320141880a0c005054058260140d0160582128001830055b7012d88016b400b56025a6812d2a4268c04b45025368129a8134cc04a6504d320129340949405a46025228169100347c01a3d0849c8124c40b0dc028620042d0021580b09c018420141d0120d80505a0282a0241300a0940503405816026b700b588018ba00c5500daf006d74036aa08b5202535026998114ac04a5500d1f0128f4072b203951004250021180307c018320141680a0940503405816 17 131071 7 127 11 2047 21 2097151
def cc_42_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb01aeb81b5aaab4c4aac4e71f398e7263019586a37bd862f9df73693d5932356bc538c44532104a041200ff8a31dc4a54429400981a1c9306f0613d002e420a42827830882c0044 0x949008a4401ca401a5100b0c8058440162c0175babead405d66af2b15751b82b8c402c5e0162e806d740b6b201b55085a8806d340368a04a5d0252c812954094a210a3e0251900e574072b20395501ca88424f8072640392a0249300a1a80b0cc0585e0142e8161380509202842014208160f8050640282a0241300e078050256645f0ae2dd9515c2b8a601b5fb21ad806d5ec46a601b4f0bda5806d1c2b68604a5f0252d81295c094a600a4f0252580291c0148604a3fb091f0068ec0346e04a330251900e57c072b60395701ca980253c0729600947004a180e4fec027c0193b00c9b80e4cc072640392f01c9580e4a80724e0492600491cf417c050b6f90570142985613c050975c047014218420fd3807c0183b00c1b80a0ccfa0640482f0141581209c050460381f0140d80e05c0502607c6e086368431940f8c400c5a0062b006d98036ca07b4d01da500ed180768a03b440251c8128c407272039310842704210801ade00d6b006b380358c038de01c6bad23500719c038cc01c630062f80316c018ae00c53085b781edb8216d609b6a085b3826d98216c607b62005af802d78016b600b5a005ab802d58016a600b5200da7806d380769a04a6f0253581299c094c600a5f0052d80295c014a601a4f00d258069240348e01a43025208068fc0347a01a3b00d1c8068dc0346a04a330251880e5bc072d60396701cb180257c012b600957004a980653c032960194900ca380650c072820193f00c9e8064ec032720193700c9a80e4cc072620392f01c9580e49c012461086f0143584219c050c60085f0042d80215c010a60184f00c2700612c0308e0184300c210420fc2107c0583d02c1e00a0ec050721083702c1a80a0cc2106402831014180120bc05056048270141180e07c0503603817014098071b8038da01c65aba31003168018ac01b6600db2802d78016b400b56005a9006d3aae69a04a3d0251c8128d4094620393d01c9c80e4d4072620184e00c210160f40b0720583502c18802d10038db5746a00e33007194036dc01b6d005af002d68016ac00b5200da755cd340947a04a390251a8128c40727a0393901c9a80e4c40309c0184202c1e8160e40b06a058310062f80316c018ae00c5300daf806d6c036ae01b53005a7802d2c0168e00b430252f81296c094ae04a530052780292c0148e00a4300d1f8068ec0346e01a3301caf80e56c072ae03953004a780252c0128e0094300c9f8064ec0326e0193301c9780e4ac0724e009230842f84216c210ae108530042780213401096008470842280210c0307e0183e02c1e8120bc05056048270241180e07c050360381701c0980317c018b600c5700629806d7eb06b601b57ab1a9802d3c0169600b47005a181297c094b604a570252980293c0149600a47005218128fc0347601a370251980e57c072b60395701ca980253c0129600947004a180e4fc032760193701c9980e4bc07256039270049181617c0b0b60585702c2980213c0109600847004218160fc0b07c0183b00c1b8160ceaa0640482f0141581209c090460381f0140d80e05c0702600d6f006b580359c01ac601c6fb8a3580719ed88c600c5f0062d80315c018a604b6f025b5812d9c096c600b5f005ad802d5c016a604b4fb59a7006d2c0368e04b43025a100e9bc074d603a6701d3180297c014b600a570052980e93ed449c01a4b00d2380e90c0748403a3f01d1e80e8ec0747403a370251b00e8d4072df6916e01cb580e5a8072cf6716601cb180e588012be0095e004ae802570012b60095a004ab802558072ab5b154004a98025480729f5914e00ca58065280328e0194601ca180e5080727e0493e01c9e80e4bc0725c0392d9e03780a1adf00ce028630042f80216c010ae0085308427a681380309601847014219ec1080907e0283b0241b80a0cc0705e0282b01c1380a08c0703e0381d0140d80e068050320281801c0b80e0580b02b540140140980a04401ade00d6b006b380358c038de01c6e00e3580719c038c607c620062f80316c018b400c570062b00314c036de01b6e00db5806da8036ce01b66015b180ad88016be00b5e005ad802d68016ae00b56005a9802d480369e01b4e02da681e9bc154d60aa6703d3180297c014b600a570052980693c0349601a4700d2182a8fc1147a0aa3b0251c82a8dc1146a0aa330251881e5bc152d60a96703cb180257c012b600957004a980653c032960194700ca182a4fc0d27a0a93b01c9c82a4dc0d26a0a93301c98d144bc2125742127084918021bc050d60286a01433816198050c60085f0042d80215c010a60184f00c2700a1340b0980184b00c2380611403086018420141f8160f80507a0183b00c1c8060dc0306a0183300c190060c4030600282f0141580a09c050460281f0140d80a05c0502607b6e025b5012d980f6c400b5e005ad002d58016a401b4e045a681e9b80f4c400a5a0052b0229340348a05a3d00d1c8068d4034620693d01c9c81a4d4072620286a02c3300613803092018420142080a1000507a028390141a80a0c409ade04d6d016b580b5a405ace02d65016b180b584018de00c6d006358031a4018ce00c6500631803184018be00c5b0062b80314c036de01b6d045b5822da4036ce01b65045b1d44d84036be0ab5b00dab81ed4c0169e00b4b005a3802d0c0b4de05a6e02d3681e97c0f4bc04a5b0152b81294c0f4a400a4f005258029280148e00a46005218228fc0347601a37025198225bc0d2da0896b01cb482259c0d2ca0896301cb081e57c172b60b95703ca980253c0129600947004a182e4fc032760193705c998124bc11256089270249180a1bc050da0286b0143480a19c050ca028630143080217c050b60285a0142b816158050a60084f0042580211c010860283f02c1f0060ec0306e028330141900a0bc0505a0282b0141380a094050460281f0140d80a05c0502602e7e0173e8035b401ad200d65006b08071b4038d201c6500e3081edf8136f409b7603db9016db80b6da05b6c02db5022da4116d005b6608db2836d900b6c405b6102db0002d78016b400b56005a9006d380969a07a7e03d390169b4094d208a6502530802968014ac01a4a00d248069180948201a3600d1a8165b4072d21396501cb08464f4072721293501c988424a4212420287a0143c8161d8050e20586601432806138030840283d0141c80a0d40506202e7e0173e8035b401ad200d65006b08071b4038d201c6500e3081edf8096e404b6d025b4812d94096c200b5a005ab012d340369401b4600da281e9f8094fa07a7c0253d0269d8094ea0da74025390169b8094da05a6c025350129a4094d005a6602532836990094c404a6102530002978014b400a56005290069380949a01a3e00d1e8165b4072d34b16501cb08424e4092620492d01c9484a494072420287a0143c8161d8050e20586601432806138030840282d0141480a0940504207b6e01db500ed980f6c400b5e005ad002d58016a401b4e035a68228f40947208a350251881a5b80f2c40095a004ab01a5340328a0593d00c9c8064d4032620286a02c33006138030840283d0141c80a0d40506208b7c025b85309f0094f006a740253801e9b01b4c8039280349200f5bc07ada02d6b016b480b59c05aca02d63016b08031bc018da00c6b0063480319c018ca00c630063080317c018b600c5700629806dbc036da06b6b035b4806d9c036ca06b63a69b0806d7c156b601b5703da9802d3c0169600b47005a181a9bc114da06a6b0253481a99c0d4ca06a630253081e97c1b4b60da5703d2980293c0149600a470052184e8fc0347601a37a59198165bc0b2dc0596d034af81a578072b60295701ca981e5480129e0094b004a500251c0128c009430349f8064ec0326e039330349780e4ac0d24e039230143780a1b4050d6028690143380a194050c6028610042f80a16c050b40285702c2b00a14c0109e0084b0042380210c0507e0583e00c1d8060dc05066028320141780a0ac0504e028230140f80a07405036028170140a80a04c05cfc02e7d006b68035a401aca00d6100e368071a4038ca01c6103dbf026de8136ec07b7202db7016db40b6d805b6a035b481ada00b6cc10b6506db2016d880b6c205b60005af002d68016ac00b5200da700ed340b4da04a6905d328129842347a04a390851a8128c40f2fc0797202cb680e5a40d2ca03961004ad002558032940194900ca300e5040326c0193509497042488050f40287902c3b00a1c40b0cc0286500c270061080507a028390141a80a0c405adc02d6d02e2e863166908aa05c5100dae806d64036aa01b5102d2e812964174aa04a5101cae80e564072aa039510143500a1a40b0cc0286102c2b00a1540307c018320173f00b9f401ada00d69006b2803584038da01c6900e328071840b6da04b6905db2812d840f4fc03a7201d3680e9a4074ca03a610052d0029580749a01a4a00d230069142747c03a3203cbf00e5f40f2f80397a04cbb00e5d41b2e80397202cb700e5b40b2d80396a01cb480e5a00b2cc0396506cb200e588072c203960004af002574012b80095a004ab00e5568e2a80095200ca700e5340927c0393a08c9b00e4c80325c0192d0143d00a1e40b0ec0287102c3300a1940309c018420140e80a0640502a0281105d260129201548804a4002c2e00610005cfc02e7d006b68035a401aca00d6100e36d151a4038ca05c61025b6812da4096ca04b6103d3f0129e8134ec04a7202d370129b40b4d804a6a025348129a00b4cc04a6505d32012988094c204a600052f002968014ac00a5209d270069280348c04a4201d1f00e8f40b2da03969034b280e5842529c139420249d00e4e40926c0393102493046494050f40287902c3b00a1c40b0cc0286502c2700a1080505a028290141280a08405cfc02e7d006b68035a401aca00d6100e368431a4038ca05c6102db6812da4116ca04b61085a7042d08074da03a6901d3280e984014b400a560251f00e8f40746a03a3203cbf00e5e8132ec0397202cb700e5b40b2d80396a01cb480e5a00b2cc0396506cb200e588072c203960004af002568012ac00952084a70065280328c0394208c9b00e4d40725c0392d0143d00a1e40b0ec0287102c3300a1940b09c028420140e80a0640502a0281100dac504d400d6980ab48035a2036d000b0b80184002c1e00a0c00b4880184002c165051a0038c807a7c04d3a0169b01b4d00da6402d3000a1000b058028200173f00b9f401ada00d69006b2803584038db4246900e328171840f6fc09b7a04dbb01edc80b6dc05b6d02db6016da8236d20db6802db301ad940d6c805b6202db0816d80016bc00b5a005ab002d482369c01b4a00da3500d080b4da04a69045328129840747c03a3d02cb680e5a40d2ca03961004ad0025580927c0493d0249700e4a409244039210143d00a1e40b0ec0287102c3300a1940b09c0284202c1f00a0f40b078028390141a80a0c80506202830 18 262143 7 127 11 2047 21 2097151
def cc_42_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x96e06540f95002530294a0651829460250039263647059101a077a74ba5aad069c1da5836960192a65b7293be442790d0733027c896f1d4a0652014c905281106882141003040001 0x8db46015f001ae001c7c036385fd180116f801b7003d3e0269a2f64c00697c00cb85f81f0050e083040be1365e00910408000a440142001e9b2f04c88114003dbe5ecdd0014d97a264bc92e0129300748809a3c01c94012491000a002828bb81204697005478028500141c0160d0036b002b500151e00a1400b05802820006b78035ac01ace00d6300e378071b8038d601c6700e31e19188018be00c5b0062d00315c018ac00c53045b7812dac116ce04b63005af802d6c016ae00b5300da7822d340369601b4700da2806d0f084de07a6ec09358269aafa4ce09a66bb13181e988014be00a5e0052d802968014ae00a56005298029480349e01a4e035268068fc0347c03a3b01d1d0068dc0346c01a3300d1901a5bc072d60696701cb180257c012b60095a004ab802558012a60194f034a680652c0328e0194500ca18124fc0927c0393b01c9c8024dc072660493201c988124bc0925a0192b00c9480649c0324a0192300c90d001bc050d6ff0670143180217c010b6008570042980613c0309c0184b00c2480611c0308601842014209fc1000907e0283b0441b80a0ceea05e0582d0141580a0a6e804e058250141180a0840703e0281b0340b80a04c01ade00d6b006b380358c038dfb946b00e33eb118c018be00c5b0062b80314c0d6dfab36ed49b5e9cda80d6cfa2366cd9b1e68d88016be00b5e005ad802d68016ae00b56005a9802d480d69f9934e00da5806d280368e01b46c59a1dccd08114de04a6b0453381298c014be00a5b0052b80294c1149e01a4b00d2381290c0747e03a3e01d1e81a5bc072d60696701cb180257c012b60095a004ab802558012a60694f00ca580651c072860493f0249f0124f40925e0492e01c9580e4a4072460492201c90cfc1bc050d6fe0670143180217c010b60085700429b9813d3c09c0184b00c2380a10cfc0841183f02c1e80a0ec050720683702c1a80a0cc050620482f0141582209c050460381f0140d81a05c0502601d7e00ebe8075d6e0ae400d6a006b30071d8038ea00c6e00635003198018c401c5eb822e806d78036a404b4d025a4812d140968201a5e00d2900e9340749203a4501d2080e8f40747404a3601d1a81e5f8072f40997601cb90025b8012da0096c004b5002598072cb64164004b1006578072bb5a15c00cad006558032aa0195400ca90265380729a0994c01ca500e524072900a94601ca282a510072840394101ca00124f80727a0392e01c96806178030a40584d01424816114050820381d01c0d00a064050300381602c0ad600500502200c54004b658c5900f2996e1440140c55c050036f96e35c01da60071b6dc8d401c6600e32806db8076d401b6600db1002d78016b400b56005a9006d380369401b4600da10069380348404a3d0251c8128d4094620194e00ca100e4f4072720393501c9880e4b4072540492601c92806138030840583d0141c8160d40506201d7db82bd0075d803aea01c7e00e3e8031b8018d400c660063100717ae08ba01b5e00da9012d340969204b45025a0806978034a403a4d01d2480e9140748203a3d01d1d0128d80746a0797e01cbd0265d8072e40096e004b68025b0012d40096601cb2d88590012c40195e00cad006558032a40794e01ca681e530072940394901ca45bc5180728b6d14401ca100e504072800493e01c9e80e4b80725a0185e00c2901613405092058450142080e07407034028190140c00e0580b02b56014014088035bc01ad600d67006b18071bc038d601c6700e3180317c018b600c570062982edbc116d60bb67045b1802d7c016b600b57005a9806d3c0369c04b4d01d3780e9ac074ce03a630052f80296c014ae00a5300d278069380349601a4700d218069080747e08a3e01d1e8068ec0746e03a3501d1980e8c8072de0a96e01cb580e59c072c603962004af802574012b60095a004ab802558072ab61154004a980653c032960194a00ca3806518032860393705c9b00e4d40725e0392e01c968421bc050d6108670143180217c010b6008570042980613c0309c0184b00c2380610c030840883f0141d82e0dc050660382f0141580e09c050460381f0140d80e0680702e03816014098035bc01ad600d67006b18071bc038d601c6700e3180317c018b600c5700629842dbc0d6d610b67035b1802d7c016b600b57005a9806d3c0369c03b4d025378129ac094ce04a630052f80296c014ae00a5300d278069380349601a4700d218069080947e06a3e0251e8068ec0946e04a35025198128c8072de0a96e01cb580e59c072c603962004af802574012b60095a004ab802558072ab60154004a980653c032960194a00ca380651803286039370849b00e4d40725e0492e01c968421bc050d6108670143180217c010b6008570042980613c0309c0184b00c2380610c030840683f0141d8420dc050660482f0141581209c050460381f0140d80e0680702e038160140980f5bc07adc03d6d006378031ac018ce00c630062f803174018b600c590062b803154018a600c5100db7806db40f6d601b6700db281ed8c036be01b5d03dad82ad64036ae01b5503da981ed440169e00b4b005a3802d0c094de04a6b0253481299c094c604a610252f812974094b604a590252b812954094a604a510052780292c0148e00a430251f82a8f80347601a37025198128c8072de0396b01cb480e59c072c60396101caf80e574072b60395901cab80e554072a603951004a780252c0128e0094301c9f82a4f8032760193701c9980e4c80725e0392b01c9380248c0f0de0286b03c3380a18c0f0be0585d0142d80a1640f0ae058550142980a1440109e0084b0042380210c1507e0a83e00c1d8060dc050660a8320241780a0ac0904e0282301c0f80a06c0702e0281300e368271a8038cc01c6500db7006db4076d401b6600db2806d90036c400b5e005ad002d58016a401b4e04da68128f40947204a350251880e4f4072720393501c98806138030840583d0141c8160d40506203d6f01eb700f5b4018de00c6d006358031a4018ce00c6500631803184018be00c5b0062b80314c036de01b6d04db5826da4036ce01b6504db1da0d84036be01b5d04dad806d5c036aa09b53005a7802d2c0168e00b43025378129b4094d604a6902533812994094c604a610252f81296c094b204a57025298129440149e00a4b0052380290c0947e01a3b00d1b8128cc072de0396d01cb580e5a4072ce0396501cb180e584072be0395b01cac80e55c072a603951004a780252c0128e0094301c9f8064ec0326e0393301c9780e4ac0724e0092304c378161b4050d60286904c33816194050c60286104c2f80a16c130ae028530042780212c0108e0084306c1fa740f80307601837014198360c80905e0282b0241380a08c0703e0281b01c0b80a04c2badc15d6d0ae350571a4298cc15c610a62b053154036ba17b5900daa85ed442f69215b410252e812964094aa04a51025248029042f47c04a3201cae80e564072aa03951004a68025142f27c0393201c950124980b0ba0285902c2a80a1442b09b5d0450bc1f05e0c829adc15d6d0a6370571b4298bc14c590ae29057144036da14b6900db285ed84094da04a69025328129842f47c04a3201cb680e5a4072ca039610bc9f00e4c8072540492602c3680a1a40b0ca028610bc1f05e0c82bad215d6100e370071b4038cb634620be2d007158036cc01b650adaf052d682f6ac15b5200da758cd340349c01a420251e8128e40946a04a3100ca70065080727a0393901c9a80e4c4072540492600c270061080b07a0283902c1a80a0c40168815d690aeb08071b6c68d401c6600e32806db8036da15b5e0bdad05ed582b6a401b4eb19a68069380348404a3d0251c8128d4094620194e00ca100e4f4072720393501c9880e4a80924c0184e00c210160f405072058350141885f17c2b8b617c570ae29806d7c036b601b5700da9806d3c0369601b4700da182e97c114b60ba570452980293c014960ba47005218068fc0347c04a3d01caf80e56c072ae03953004a780e52c0128e0094300c9f8064f8032760193700c998064c80725e0892e00c9580e49c07246039220842f80a16c210ae028530842780a12c2108e0284300c1f8060f8030760183700c198060c81105e0282b05c1380a08c0703e0281b01c0b80a04c2f8be15c5b0be2b85714c036be01b5b00dab806d4c0369e01b4b00da3806d0c214be06a5b0852b81a94c0149e00a4b0852380290c0347e01a3e01d1e81257c092b604957024a980253c0929600947004a18064fc0327c0193b00c9b8064cc032640492f024968064ac0924e049250249184217c050b6108570142984213c0509610847014218060fc0307c0183b00c1b8060cc030640682f0141584209c050460481f0140d81205c0502602c54 18 262143 7 127 11 2047 21 2097151
def cc_42_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xf200f102e31cc3408af1586554084f894e03488b488045864501450044813d0f3d003d00388916451600160016001600079d0780040703810301008500010000 0xda4204d000d6dd9e36a035b3002d88016bc00b5a005ab002d480d69c01b4a00da3658d080747c03a3d02ca76745080b27a0293902c9a8164c4010b4008560241f0120f40905c038290241100e0840d8fc06c7d0363e6811e80d8ec06c750363a0031b8018d400c660063101b178038b401c56caa29022df4116ea03b4e01da681a9f80d4fa00a6e00535002998014c5a125e00d2d00695b184a406a4ed01268269300947c03a3a01d1b0128c80d2fa06975004b50025980929c0494d0249f00e4e409264039310249680e4a40924a039214f82f0461482309a028490342280a1040b05a1182a0141480a0a33e04c05825ce01200a08401ade00d6b006b380358c038de07c6b00e3381f18c018be00c5b0062b80314c0f6de07b6d025b581ed9c116ca04b63005af802d6c016ae00b53045a7806d2c0368e04b430353781a9b80d4da00a5f0052f00296c014b400a570052b00294c014a407a4f0552700692c0349401a4700d2301e90c0f48404a3f0251f00e8ec0747407a3701d1b0128cc094640696f034b680e5ac0d2ce0696501cb180257c012b600957004a981a53c032960194701ca18124fc072760093701c998124bc0925a0392b01c9481a49c0924a0392301c9081e1bc050d6078670143180217c010b6008570042982a13c1509c0184b00c2380a10c150840483f0141d8220dc050660782f02c1680a0ac0f054028290141401e09c0f04c0582502c1200a08c050420381f0140d81a05c0502600d6f006b580359c01ac601c6f00e3580719c038c600c5f0062d80315c018a606b6f03db701adac0d6d406b6704db301ad8c0d6c400b5f005af002d6c016b400b57005ab002d4c016a401b4f00da701ad34114de04a6b0453381298c014be00a5b0052b80294c0349e01a4b00d2380690c0d46e06a360451a81a5bc072d60696701cb180257c012b60095a004ab802558012a60194f00ca580651c03286069370349b01a4d40925e0492e01c9580e4a40124e039230249100e484230de0286b08c3380a18c010be0085b0042b80214c0309e0184e00c2580611c03086018420341f8160f405076028390341b8160d405066028310241780a0ac1104e0282301c0f80a06c0d02e028130362e01b150116a803b4c0352a0069300d2a80494cc11ae006d53284f809a7400d1e01e8e00346801a3008c282049000f2d991164bc9ae006d500f4f99027400d1e0268e00346801a3008c2800a0e32c0699437803db8006db0036d006b6400db002a9332204814d7c006b801b1c00d6f801b7800dba006dc0136d1903600453e0069c00d2f80197002c3e00a1c0014d98e264c69260128f007468039280249200a0a00b04801d7ecc2b90035a801acc06c7ecba3d01b1db2a8e400c6e00635003198018c401c5e0362e81b170038b401c5600e2a807150116ba01b5501da700ed34076999327ec913d63c9db184e400a6e00535002998014c401a5e0352e8069380349a01a4c00d1f00e8e80346c01a32004b50025980d2ba01955024a7012534092980493e01c9c8124c8072620492d00c94806494032420185e00c2c806148050a21185008c2680a1240d08a0284102c1680a0a40b04a0282100e370071b4018b400c56045a6e28d2b1268c08b45c29368269a8134cd7f265035268269281348c06a4503522002568012ac0694dc40a561c5180d28a0493e01c9c8124c8072620284901420e151c0038d806c60c193c01e9c0134c887040be132002913066f809b74c112e01e8f10c0a085040 16 65535 7 127 11 2047 21 2097151
def cc_42_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xffc0faca76dd3816bbfc1d7b0aba075b83ac82d2c72910b4586a103d08027e0d3e819ec14e81e2898e4df6fc5306f167387c6f3d81184d0be083f40047681220040a0004 0x35220071bb7c8c400c5a0062b012d340368a07a6e04d350269980f4c400a5e0052d002958014a401a4e035268068f80347401a3600d19002568012ac0394d00ca28124f8012720393201c9880e4b4032520192500c908061380309201842014208461000b05a0282902c1280a08401ade00d6b006b380358c038dfc046b00e33efd18c018be00c5b0062b80314c0d6de06b6e035b5826da80d6ce06b66035b181ed88016be00b5e005ad802d68016ae00b56005a9802d480d69e06b4e00da5806d280368e01b46035a1ef4d08094de04a6b0253381298c014be00a5b0052b80294c0949e01a4b00d2381290c0147e00a3e0051e80e5bc072d60396701cb180257c012b60095a004ab802558012a60394f00ca580651c072860393f0249f00e4f40725e0492e004958024a4072460392201c908461bc050d6118670143180217c010b6008570042984213d4a09c0184b00c2380a10c230840683f02c1e80a0ec050720683702c1a80a0cc050620482f0141581209c050460381f0140d80e05c0502600d6f006b580359c01ac601c6fe6a3580719f8e8c600c5f0062d80315c018a608b6f025b5822d9c096c600b5f005ad802d5c016a608b4fe31a7006d2c0368e04b43e29a100e9bc074d603a6701d3180297c014b600a5a0052b802958014a603a4f00d2580691c0748603a3f0251f00e8f40746e03a3501d1980e8c8072dfc416e01cb580e5a8072cfc216601cb180e588012be0095e004ad802568012ae00956004a98025480729fc114e00ca58065280328e0194601ca180e5080726fbc13601c9a80e4bc0725c0392da183780a1ae0e0ce028630042f80216c010ae0085308427a90138030960184701421a201080907e0283b0441b80a0cc0705e0282b01c1380a08c0703e0381d0140d80a0640702e058150140980a044134980282802c120075f803afa01d75dc2b90035a801acc01c7600e3a8031b8018d400c660063100717b708ba07b7e04dbd026dd80f6e400b6e005b5002d98016c401b5e00dad006d58036a409b4e035a681ad3015695ba349055a402ad180d68a06b4404da1648d041368008a4d025248229140948203a3e01d1e8025a8012cc0694d01ca481a514072820493e0249e8124b8072520492201c90806178030a40584d01424816114050820583d0141c8160d40506200c54055ac026d40034b009a500352201e9300747004a300249600e480034dc01a6a03533006988014bc00a5a0052b0029480349c01a4a00d230069080947c03a3a01d1b0128c8012b4009560249680e4a40924a0392100c270061080b05a0282902c1280a084038b009c50c69a6016130050818a35003da601ed0011489b1148d78a2012d33124a003a4003d1e01e8c017271ae134c41a801ed300f681b124805d2201a51009460039300249000ed330e4a004a400351e01e8c35e271ae13400ebeee15e803aec01d7500e3f0071f4018dc00c6a00633003188038bdb845d03dbf026de8136ec07b72005b7002da8016cc00b6200daf006d68036b201b5800dab006d4b306a38635003da701ad340d699b734adb1a4ed4d236868c06b45035a201ed0b1868207b4004526ecc9280949204a48d91230229141148804a4101d1f00e8f4012d400966034a6ec05280729203948d68a301a5140d288039410249f0124f40925c039290249100e484030bc0185202c2680a1240b08a0284102c1e80a0e40b06a02831036b781f5b80dada00c6f0063580319c018c600c5f0062e80316c018b200c570062a80314c018a201b6f03db5806d9c0f6c601b5f00dae81ad6c156b201b5700daa81ad4c0d6a200b4f005a5802d1c0168607a6f0253581e99c094c606a570352b0229540149e00a4b0052380290c1147e01a3b00d1b8128cc0d2de0396b034b380e58c0d2ae06956034aa80253c0129600947004a181a4fc032760193701c998124bc072560092701c9181e1bc050d6078670143181a17c0b0ba0285b0142c81a15c0b0aa028530142880213c01096008470042182a0fc1507c0183b00c1b80a0cc150640482f0141582209c050460381f0140d81a05c0502601b58c11a8006d300369001b4403da00129201148803948034a201b1f80d8fa06c7c0363b01b1d40d8e9a0472006370031a8018cc00c620362f007168038ad97452045be822dd40769c03b4d0353b01a9d4014dc00a6a0053300298b544bc01a5a00d2b6489480d49da024d03d260128f80747403a360251901a5f40d2ea0096a004b30125380929a0493e01c9c8124c8072620492d01c9481249407242a305e08c290461340509206845014208160b40505205825014108271a8038cc01b6e035b5006d98036c400b5e005ad002d58016a401b4e04da68228f40947208a3502518802568012ac0693d01c9c81a4d4072620184e00c210160f40507205835014188035bc01ad600d67006b18071bc138d601c6704e3180317c018b600c5700629822dbc116da04b6b045b3822d94096c600b5f005ad802d5c016a608b4f00da5806d1c0968606a670353301a994014be00a5e0052d802968014ae00a56005298029481349fa824e00d258069280348e01a4604d218269080947e04a3e01d1d80e8e81146e03a36025198128c80d2de0696d01cb581a59c0d2ca03963004af80256c012b400957004ab00254c0d29e0194b00ca380e50c0927e0393b0049b80e4cc0925e0492d01c9580e4a40d24e0492501c9180e484130de0286b04c3380a18c010be0085b0042b80214c1b09ea204e00c2580611c050860d8420241f80a0ec1106e0283304c178160b4050560282904c13816094050460282101c0f80a06c0d02e0281306d2600a8f0038dc09c6a00e33027188018bc00c5a0062b003148036dc09b6a00db3006d88016bc00b5a005ab002d480369c06b4d045268069240348a04a410451e8068e40346a01a31004ad0025580d29a0194900ca280e5040d27a0193900c9a8064c40309c0d84d508260061240308a01842014208361034c07c0583d02c1e00a0e40b06a0d8320141880a0c00547c02a3d00425002118018be00c5b0062b80314c036be09b5b04dab826d4c0169e00b4b005a3802d0c114be04a5b0452b81294c0149e00a4b0052380290c1147e01a3b0451b8128cc0d2be0395b034ab80e54c0129e0094b004a500251c0128c009430349f8064ec0d26e039330249780e4ac0124e0392304c2f80a16c130ae028530042780212c0108e0084306c1fe900f8050760d837014198360c80905e0282b0441380a08c0703e0281b0340b80a04c0dade06d6e04eb68031bc0d8dc00c6d0a6360031ac018d200c670063280318c018c400c610063000317c018b600c5700629806dbc0d6dc01b6d00db601adac0d6d201b6700db281ad8c0d6c5a5361d19b0006d7c136b601b5704da9802d3c0169600b47005a181a9bc0d4dc08a6d0452f81296c114ae04a530052780292c0148e00a430451f8068ec0346e04a33034b781a5b80d2da0695f01cad81a55c072a60094f004a58025280128e00946004a181a4fc032760193701c998124bc072560092701c9181a1bc0d0dc0586d02c3600a1ac050d20686702c3280a18c0d0c4028610143002617c050b6098570142980213c0109600847004218360fd4007c0183b00c1b80a0cc1b0640482f0141582209c050460381f0140d81a05c0502601b58bc9a8006d300369001b4404da00161300508006b740353e0028d01b0519e0240363e01b1d33c2980292c 17 131071 7 127 11 2047 21 2097151
def cc_42_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xebc93903ee18534a78c47c6f0c2bc006ee83bb806cc44a53be869c939c616ef79195b5dd605a55f4457a055d0354c51528150a811fc63b19cbddd219bc771e0ffbc077101410000a 0xbadde056a02eb302b58bbe8dc18c620162f00b174036ba01b5900daa806d440169a00b4505d2e8129640b4aa04a5101cae806564032aa01951014350161980b0bc0285d02c2700a124050840284100c1f0060c8050540582601c0f00a04bd68be18c5bf522b86314c036be01b5b00dab806d4c0169e01b4b005a3802d0c174bfe725b05d2bf9094c1749fe124b05d2386290c0347e01a3b00d1b8068cc072be0395b01cab80e54c0129e0194b004a380250c0327e0193b00c9b8024cc0725e0392b01c9380e48e8e0be0285b8602b80a14c3109e0284bef02380a10c0307e0183e00c1d8060dc030660183209c1780a0ac1704e0282301c0f80a06c0702e0281303db701ed88016b400b56045330129940349c01a420451f0128f4012b4009560249f0064c8072520392100c270061080905a05825006b78035ac01ace00d6300e378071ac038ce01c630062f80316c018ae00c53045b781edb8116d609b6a045b3822d98116c607b62005af802d78016b600b5a005ab802d58016a600b5200da7806d380369601b4a00da3806d180368601b42045378129afb84d408a670453301298c014be00a5b0052b80294c0349e01a4e00d2580691c0348601a4201d1f80e8f80747a0396f01cb580e59c072c60095f004ad802568012ae00956004a980653c0329601947004a180e4fc0927c0393d00c9d8064e40326e0193500c998064c8032620193001c978124b8072560392900c9380e48c072440392108c3780a1ac230ce028630042f80216c010ae0085300c27806138030960184700c218061081107e0583d0141d80a0e41106e058350141980a0c40905e1182d0141582209c1104a0282301c0f80a06c0702e02813006b78035ac01ace00d6300e378071ac038ce01c630062f80316c018ae00c5305db7fc8dac176cfef363005af802d6c016ae00b5300da7806d2c0368e01b4301d37fb89b8074d603a6701d3180e988014be00a5b0052d00295c014ac00a5300d2780e9340349601a4a00d238069180348a03a3fe791f00e8ec0746e03a3301d1900e5bfda2dc0396b01cb500e59fd82cc0396301cb100257c012bc0095d004ae00256c012b400957004ab00e557ba2a800953004a900653c0329c0394d01c9f8124f8072760393a01c9bf6c4d8072660393200c978064b80325b4606f01435c2c19c050c60085f0042d80215c010a60184f00c2700612c0308e0184300c2104e0fc050760b8370141980e0bc05056038270141180e07c0703a0281b0140c80e05c0b02a02813014088075f803afa01d75ec2b90035a801acc01c7600e3a8031b8018d400c660063100717bb08ba04b4d025a4812d140968207a7e0253d0269d8094e400a6e00535002998014c401a5e00d2d006958034a409a4e025268269300949404a490252402a9180948a0aa44025210129040948003a3e01d1e806578032a40694d01ca481a514072820493a01c9c8124d80726204926e0092806178030a40584d01424816114050820482d014148160940504200c54025a601e8f00946004b4c00ebef615e803aec01d7500e3f0071f4018dc00c6a00633003188038bdd845d025a6812d280969204b48eb9a3012d141768804b4103d3f0129e8134ec04a72005370029a8014cc00a6200d2f006968034ac01a5203d270129340f49804a4a02524812923ac48c04a4505d220129080948204a4001d1f00e8f4032bc01952034a680e5240d28a039410249d00e4e40926c03931024936fc494030bc0185202c2680a1240b08a028410241680a0a40b04a02821026b78135b809ada00c6f0063580319c018c600c5f0062e80316c018b200c570062a80314c018a201b6f03db5806d9c0f6c601b5f00dae81ed6c156b201b5700daa81ed4c0f6a200b4f005a5802d1c0168604a6f025358129a4094ce04a630253081297c094ba04a5b01d2c81295c094aa03a5301d2880293c0149600a47005218128fc0347601a370251981a5bc0d2da0396b034b381a594072c60695f034ae80e56c072b206957034aa80e54c072a20094f004a580251c012860693f0549f0064ec0326e03933054990024bc072560492701c9181e1bc050d6078670143181e17c0b0ba0285b0142c81e15c0b0aa028530142880213c01096008470042182a0fc1507c0183b00c1b80a0cc150640482f0141581209c050460381f0140d81a05c0502609c6a00e33006db8096d401b6600db1002d78016b400b56005a9006d381369a04a3d0251c8128d4094620194901ca081a4f4072720693501c98806138030840583d0141c8160d40506204d6f026b70135b4018de09c6e006368531b0018d600c6900633803194018c600c6200630803180018be00c5b0062b80314c036de01b6d04db5826da4036ce01b6504db1f4cd84036be09b5b00dab826d4c0169e00b4b005a3802d0c094de04a6d01d3580e9a4094ce04a650253180e984094be04a5b0252c81295c094a604a510052780292c0148e00a430251f8068ec0346e04a33034b781a5b4072d603969034b381a594072c603961034af81a574072b606957034aa80e54c0129e0094b004a380250c0d27e0193b00c9b80e4cc0125e0392b0249380e48c130de0586d0143580a1a4130ce058650143180a184130be0285b04c2b80a14c0109e0084b0042380210c1b07ea803e00c1d8060dc050660d8320241780a0ac0904e0282301c0f80a06c0d02e02813006b78035ac01ace00d6300e378071ac038ce01c630062f80316c018ae00c5305db781edb8176d609b6a05db3826d98176c607b62005af802d78016b600b5a005ab802d58016a600b5200da7806d380969a04a6f0253581299c094c600a5f0052d80295c014a601a4f00d258069240348e01a43025208068fc0347a01a3b00d1c8068dc0346a03a3301d1881a5bc072d60696701cb180257c012b600957004a980653c0d29a0194b00ca3806514032860693f0349e8064ec032720193700c9a8064cc032620092f01c9580e4a40924e0392301c9084e1bc050d6138670143180217c010b6008570042980613c0309c0184b00c2380610c030840b83f02c1e80a0ec050720b83702c1a80a0cc050620482f0141581209c050460381f0140d81a05c0502600d6f006b580359c01ac601c6f00e3580719c038c600c5f0062d80315c018a606b6f035b581ad9c0d6c600b5f005ad802d5c016a601b4f00da700ed34094de04a6b0253381298c014be00a5b0052b80294c0349e01a4b00d2380690c0947e04a3d0251d8128e80946e06a360251a8068cc092de0a96e024b581259c092c604962004af80256c012b400957004ab00254c0329e0494d00ca58065280328e0194600ca280650c0927e0493d00c9d8064e80326e0193600c9a8064d0032660392f01c9700e4b4250de0286b0943380a18c010be0085b0042b80214c0309e0184e00c2580611c03086018420341f80a0ec0d06e028330241780a0ac0904e028230240f80a06c0902e02813006b78035ac01ace00d6300e378071ac038ce01c630062f80316c018ae00c53025b7812dac096ce04b63005af802d6c016ae00b5300da7806d2c0368e01b430253782a9b8094d604a6702531812988014be00a5b0052d00295c014ac00a5300d2780692c0349401a4700d2300690c0747e03a3e01d1e80e5bc072d60396701cb180257c012ba0095b004ab80e554012a60194f00ca700e5340327e0393b01c9d00e4dc0926c0393301c938124980724a1386f0143584e19c050c60085f0042d80215c010a60184f00c2700612c0308e0184300c210120fc0507604837014198120bc05056048270141180e07c0503603817014098035bc01ad600d67006b18071bfb28d601c67eaa3180317c018b600c5700629812dbc096d604b67025b1802d7c016b600b57005a9812d3c0369601b47025a18129bfa84dc04a6b0253501299fa44cc04a630253100297c014bc00a5b0052d00295c014ac00a530052901293fa249c01a4b00d2500691c0348c04a430252100e8fc0747c03a3d034b780e5ac0d2ce03963004af80256c012ae00953034a7f40538032960194701ca1f3c508072760493a01c9c8124dc0926c0393301c9881249c0924dbc125a203780a1ae120ce028630042f80216c010ae0085373827a9c138030960184701421a241080907e0283b0241b80a0cc0905e0482d0141580a0a40904e058250141180a0840703e0281b0340b80a04c03afc01d7d00ebaf315c801ad400d6600e3b0071d4018dc00c6a00633003188038bdcc45d00daf006d481169a04b49045a2812d04014d400a6601d2680e9240748a03a410251f00e8f40746a03a3203cbf00e5e8132ec03972004b70025a8012cc0096200caf006568032ac0195204ca700e534132980394a01ca480e5201528c03945054a200e5080728203940e009b00e4d40725c0392d00c2f0061480b09a0284902c2280a1040703a0281902c0a80a044018a803b4c03c9e00e4c0016b400b5600d270069080947204a3103cb700e588012b40095600ca70065080d27c0393d0349300e4940309c0184201c0e8160540769801b6e01db5006d98036c400b5e005ad002d58016a401b4e00da5006d180368401a4e00d2101a8f40947206a3502518802568012ac0393d01c9c80e4d4072620392d01c92806138030840583d0141c8160d40506201d7de62bd0075d803aea01c7e00e3e8031b8018d400c660063100717b988ba01b5e00da9022d340969208b45025a08029a8014cc03a4d01d2500e92407491cb24601d22f289100748204a3e01d1e80e8d4074640797e01cbd0265d8072e40096e004b5002598012c40195e00cad006558032a40794e01ca681e530072940394901ca47245180728bc814401ca100e50407281bf13601c9a80e4b80725a0185e00c2901613405092058450142080e0740503205815014088035bc01ad600d67006b18071bc038d601c6700e3180317c018b600c5700629822dbc116d608b67045b1802d7c016b600b57005a9806d3c0369c04b4d01d3780e9ac074ce03a630052f80296c014b400a570052b00294c0349e01a4b00d2380690c0747e03a3d01d1d80e8e80746e08a3601d1a8068cc072de0a96e01cb580e59c072c603962004af80256c012b400957004ab00254c0329e0394d00ca58065280328e0194600ca280650c0727e0393d00c9d8064e80326e0193600c9a8064d0032660392f01c9700e4b4210de0286b0843380a18c010be0085b0042b80214c0309e0184e00c2580611c03086018420441f80a0ec1106e0283301c1780a0ac0704e0282301c0f80a06c0702e02813006b78035ac01ace00d6300e378071ac038ce01c630062f80316c018ae00c53025b7812dac096ce04b63005af802d6c016ae00b5300da7806d380969a03a6f01d3580e99c074c600a5f0052d802968014ae00a560052980693c0349601a4700d2180e8fc0747a01a3b01d1b80e8d4074660396f054b700e5ac072ce0396301cb100257c012b60095a004ab802558012a60194f00ca58065280328e0194600ca180e4dc0926c0393501c9780e4b80725a1086f0143584219c050c60085f0042d80215c010a60184f00c2700612c0308e0184300c210120fc05076048370141980e0bc05056038270141180e07c05036038170140980f5bc07adc03d6d006378031ac018ce00c630062f803174018b600c590062b803154018a600c5100db781edac036ce07b6300daf806d740f6b60ab5900dab806d540f6a607b51005a7802d2c0168e00b4303d3781e9b4094d607a670453281298c0f4be06a5d0252d8129640f4ae08a55025298129440149e00a4b0052380290c1147e0aa3e00d1d8068dc094660aa3201cb780e5ac072d20396701cb180e584072be0395d01cad80e564072ae0395501ca980e5440129e0094b004a380250c0727e0193b00c9b80e4cc0725e0092b01c9380e48c0f0de0286b03c3380a18c0f0be0585d0142d80a1640f0ae058550142980a1440109e0084b0042380210c1507e0a83e00c1d8060dc050660a8320241780a0ac1104e0282301c0f80a06c0702e0281304e35007198036dc03b6a00db3006d88016bc00b5a005ab002d480369c09b4d00d248129041147a04a390451a8128c4012b40095601c9e80e4e40726a0393100c270061080b07a0283902c1a80a0c407ade03d6e01eb68031bc018da00c6b0063480319c018ca00c630063080317c018b600c5700629806dbc036da09b6b04db4806d9c036ca09b63e19b0806d7c136b601b5704da9802d3c0169600b47005a18229bc114da04a6b0253482299c0d4ca04a630253082297c114ba04a5b0452b822954094a600a4f0052580291c0148608a3f00d1d8068dc094660396f01cb680e5ac072d20396701cb280e58c072c20395f01cad80e564072ae0395301ca880253c012960094a004a3802518012860393f00c9d8064dc072660392f0049580e49c072460986f02c3680a1ac050d20986702c3280a18c050c20985f0142d82615c050a60084f0042580211c010860d83f5301f0060ec0306e0283306c190120bc05056088270141180e07c0503603817014098035bc01ad600d67006b18071bc038d601c6700e3180317c018b600c5700629842dbc0f6dc10b6b04db5042d9c136cc10b6303db1002d7c016bc00b5b005ad002d5c016ac00b53005a9006d3c0369c03b4d045378129ac114ce04a630052f80296c014ae00a5300d278229340349601a4700d2280690c1147e06a3d00d1d8068e40346e01a3500d198068c4072de0396b01cb380e58c012be0095b004ad00255c012ac0095300ca780652c032920194700ca180e5040327e0193d00c9d8064e40326e0193501c9980e4c40725e0492e0049580e49c07246039220843780a1ac210ce028630042f80216c010ae0085300c27806138030960184700c218061082107e0583d0141d80a0e42106e058350141980a0c40905e0282b0441380a08c0703e0281b01c0b80a04c0d6980ab48035a2026d00036b1be350035a6634d200d68807b40025240229100729006944 18 262143 7 127 11 2047 21 2097151
def cc_42_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb800ad020aa53a9c99a2e8a62d28a3d1f66571f75916d6126574a052f49352d48898f95232b749271159e045220d87836000d4082520090082204048801181044040120002040001 0x5a95001a4401edb809b6a026d9807b62800d7816b5a05ad59ff352006d3803b4d0228f404a390228d404a3102a5b80a9627f85780b95200652801949006518039410064d8019350124b804922006138018420160f4028390160d4028310139f804e7d02f5f800d7d7f55f000d790035d400d720035c400d700071f401c790071d401c7102edf810b7d042df008b7a01ade406b78022dd80bb75022dd00bb7201adc406b7001edb809b6a026d9807b62002d7800b5a002d5800b52006d3803b4d02a9f80aa7d02a9b804a6902a98804a6100296800a560228f404a390228d404a3102e5f80697d01a5f00397901a5d40b97200e5c40397002a5b80a9620025680095600652801949006518039410064d8019350124b8049220161f4028790161d402871006138018420160f4028390160d40283101f1b807c6200316800c56012d3403b4a00ed1804b4500ed1004a490129040796e01e5880095a002558019460065140a93a00e4e40a93600e4c40492e0124880a83e02a0c807b6e026da809b6601ed8800b5e002d6800b56002d4801b4e00ed3404a3d0128e404a350128c40194e0065080593d0164e4059350164c40786e01e1880085a0021580184a0061240184600e104018360060d40482e0120880581e01604807c7e0271e809c7601f1c800c6e0031a800c6600318801c5e00f17404b7d012de80ab76012dd401b5e006d4804b4d012d2404b45012d040aa7e0129f400a6e0029a800a6600298801a5e012975fb25c00696801a5600695401a5400694806a4e01293406a4c01292804a4901292010a4601291410a4401290804a4101290004a3e0128f40797e01e5c80096a0025980195a0065640195600e544019460065140493e0124c80492e0124b40492c00e4a4069250124880392100e4800185e0061480584d00a1240584500a1040482d0120a80282900a0a004826016095fa02400a08400d6f0035ac00d6700358c08c6f01f1b808c6b0271a808c6702319808c6301f18800c5f00317800c5b00316800c5700315800c5300314801b6f006dac01b67006d8c00b5f002d6c00b57002d4c01b4f006d3401b4b006d2401b47006d1401b43006d0408a6f0129ac08a6701298c00a5f00296c00a5700294c06a4f01a93806a4d0068fc01a3e0068ec01a370068cc01a3201a5bc0396b01a59c0396300257c0095b002568009570025580095300653c0194e0065340194c00652c0194900651c0194500e50c0494200e5040093f0064ec019370064cc0492f0124b80692d0064ac0692701a494039230124881086f00a1ac1086700a18c0085f00216c0085700214c0884f0161340284b00a124088470161140284300a1040183f0060f80183b0060dc018330060c80482f00a0ac0882700a08c0381f00a06c0681700a04c03d6f00f5b803d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5700315400c53006dbc01b6b006d9c01b63006d7c01b5d006d6c06b5a006d5c01b56006d5401b53002d3c00b4b002d1c00b4301a9bc06a6d01a9ac06a6a01a99c09a6601a99401a6300697c01a5d01a96c06a5a00695c01a5600695401a5400694c00a4f00292c00a4700290c01a3f0068f803a3d01e5bc0a96b02a59c0796301a57c0695b0125640695701a54c0495100253c0094b00251c009430064fc0193b0064dc0193301a4bc0692b01a49c0692301e1bc0286b02a19c0286301a17c0285b01a15c0285300213c0084b00211c008430060fc0183e0060ec018370060cc0183201a0bc0282b01a09c0282304a07c0281b04a05c028130035bc00d6b00359c00d630071bc01c6b00719c01c6300317c00c5b00315c00c53006dbc06b6b026da80ab67026d9806b63002d7c00b5b002d5c00b53006d3c01b4e00ed3407a6f02a9ac0aa6701e98c00a5f00296c00a5700294c01a4f00692c01a4700690c06a3f0428ec0ba3701a8cc0396f01a5b80396d00257c0095b002568009570025580095300653c0194b006528019470065180194300e4dc1093600e4d40392f0124b80392b00e49c0392300e4880786f00a1ac0a86700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080683f00a0ec1083700a0cc1082f00a0ac0b82700a08c0381f00a06c0381a00e05c0381600a04c00d6f0035ac00d6700358c01c6f0071ac01c6700718c00c5f00316c00c5700314c10b6f818db806b6b814da810b67810d9806b6380cd8800b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3803b4d8089be0126b7f099df926300297c00a5b00295c00a5300693c01a4b00691c01a4301a8fd9923d0428ec04a390428ddf823501a8cc04a3101a5bdf716e00e5ac0696700e58df616200257c0095b002568009570025580095300652c0194a006524019470065180194300e504019370064d80193501a4bdd012e00e4ac0692700e48d6a1225241bc0286b44819c0286300217c0085b00215c0085300613c0184e00612c0184700610c0184201a0fc0583d00a0ec028390420dc0583500a0cc028311b40bc0282b0d409c0282300e07c0281b01a05c0281300e9b803a6200296800a5600692801a460128f803a3200e5a8099660025740095a002558039557a05500194e00e5340493e00e4c80692e00e4b40184e0061080381d01605404b6d012d9403a6e00e9a808a6600e98800a5e00296800a5600294801a4e00692801a4600690804a3e00e8e803a3600e8c80095a0025580493e00e4c80392d0064a4019250064840184e0061080582d00a0a40582500a0840ac7e0131f404c750131c800c6a0031980bb76012dd400b6e002da800b66002d8801b5e006d6801b56006d4804b4e012d340aa7e00e9c800a6a00299803a5d00696801a5600695404a4e00e90803a3d00e8e803a3900e8e004a3600e8d5f423400e8c40797e00e5e80997600e5c80096e0025b40096c0025a80096600e595e71640025880195e00e5740494e00e5340494c00e5280494600e515dc14400e5080493e00e4f40493c00e4e80393900e4e00493600e4d5f313400e4c80393100e4c00192e0064b40185e0061480483d00a0e40583500a0c40381d00a0640581500a04404b6d012da80ab66012d9401b4e006d0807a6e00e9a803a6600e98800a5e00296800a5600294801a4e00692801a4600690804a3e00e8e803a3600e8c80796e00e5880095a0025580394d006528019460065140493e00e4c80492e00e4b4019290064940192200648401920006138018420160b4028290160940282100693801a4201e5b8039620025680095600e5340194a006518019450124f8039320164b80392201e1b80386a026198038620021780085d0021700085a00215803855794150008520061380384d0120f80383a0120d8038320160b80382a016098038220060780181d0131f404c7a02b1d804c7500717801c5202adf804b7d002db800b6a002d9800b62006d7801b5a006d5801b52012d3804b4d01e9f803a720029a800a6600e97401a5a00695801a5501293803a420128f803a3d0128f003a3900e8d403a3200e8c403a3001e5f80397a0265d8039720025b80096d0025b00096a00259803965790590009620065780395d0125380394a012518039420124f80393d0124f00393a00e4e4039380124d8039357c44d00393200e4c4039300064b80192d006178018520120f40483a00a0e4028380120d8058357c00d00283100e074028190160540281100f5bc03d6e00f5b400c6f0031ac00c6700318c00c5f00317400c5b00315c00c5500314c01b6f006dac01b67006d8c01b5f006d7401b5b006d5c01b55006d4c00b4f002d2c00b47002d0c07a6f02a9ac0aa6701e98c06a5f02a96c04a5902a95c06a5301294400a4f00292c00a4700290c01a3f0068ec01a370068cc0196f00e5ac0396a00e59c0996600e58c0395702a5580395500253c0094d00252c0094700e514009430064fc0193e00e4f40392f00e4ac0392700e48c0786f00a1ac0a86700a18c0685f00a16c0a85700a14c0084f00212c0084700210c0183f0060f80183b0060dc018330060c81382f00a0ac0b82700a08c0381f00a06c0381700a04c03d6f00f5b803d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51006dbc01b6b006da401b67006d8c01b61006d7c01b5d006d6c01b59006d5c01b55006d4c01b51002d3c00b4b002d1c00b4301e9bc07a6d01e9ac07a6702e99407a6301e97c07a5d01e96c04a5901e95c08a5501e94c04a5100293c00a4b00291c00a430068fc01a3b0068dc01a330065bc0396b00e5a40396700e58c0396100657c0195d00656c0195900e55c0395500654c0195100253c0094b00251c009430064fc0193b0064dc0093300e4bc0392b00e49c0392301e1bc0786d00a1ac0786743c1940286301e17c0585d00a16c0285901e15c0585500a14c0285100213c0084b00211c008430060fc0183e0060ec018370060cc0183204e0bc0282b02e09c0282300e07c0281b00e05c0281300f5bc03d6e00f5b400c6f0031b400c6b0031a400c6700319400c6300318400c5f00316c00c5700314c01b6f006db401b6b006da401b67006d9401b63006d8401b5f006d6c01b59006d5c01b53006d4400b4f002d2c00b47002d0c09a6f0229b409a6b0129a409a6702299409a6301298409a5f02e97409a5b02695c09a5502694c00a4f00292c00a4700290c01a3f0068ec01a370068cc0396f0265b80396d0065ac0196900659c0196500658c019620065840196000e57c0995e00e56c0395900655c0395300e5480395100253c0094b00252800947002518009430064fc0193b0064dc0093300e4bc0392b00e49c039230261bc0586d00a1ac0286902619c0586500a18c0286102617c0d85d00a16c098570261540285300213c0084b00211c008430060fc0183e0060ec018370060cc018320360bc0282b02e09c0282300e07c0281b00e05c0281302b5b80ad6d02b1a818c6902b1980ac6102b15814c55006d7401b59006d5401b51006d2400b4102a97404a5902e95404a5178c92418a410065740195900e55401951002534009450161740285901615402851062135df0450060f8018320535b818d6d02b1b80ac6d02b17814c5902b14818c51006db401b69006d9401b6102e9b404a6902e99404a610525b80396d07a5b00196900659401962006584019600161b402869016194028610060f8018320060f80183202adb804b6d012d9404b62012d680bb5602e99804a6506297804a5a7a495804a5200693801a4a00691801a420128f804a3d00e4b40392a00e4a403928012498039257a049003921006138018420120b4028290160940282101a570019500064f80193201607803812012db404b6a02ad9804b65006d3801b4202a9b804a6d06297804a5a79895804a5200693801a4a00691801a420128f804a3d00e4b40392900e49403921006138018420120b40482a00a0a402828012098058257940900282102e9500bc6c78d5b818d62012da80bb6602ed7804b5d012d5404b52006d3801b4202a9b804a6a78899804a6202e95804a5500693801a4a00691801a420128f804a3d0064b40192900e49401921006138018420120b4028290160940282100b15002c58 18 262143 7 127 11 2047 22 4194303
def cc_42_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0407bd87eca5bb005e8873a200e60536d56d05630ce9bee8add3db1ab69fce9c7723d6980bd5eea86d9c5a81c65695763f55cf920ed3a1c4b6e31ebe04b5f09928014a000080000 0x6a340135f001b7c878dc004a7801a9d009a6401a49004d6e01358800c5d00315401b5e006d7401b55022d4804a6a02699808a5601295401a3e0128f40395900e5440094a0025180492d01a4940183e0060c804d7c00f5a004d6001a570039500135b803d6a00f59804d6200317400c5900315400c51006d7401b59006d5401b5100697401a5901295401a5101a57403959012554039510025280094601617402859016154028510060f8018328655b807d6d0031b400c65006da401b610129a404a6101e5b80796d01e5780395901e54803951002528009460161b4058650060f80183200f9f803e7d0035f400d790035d400d710071f801c7d0071f001c790071d6214720071c61f470874df804b7d870df004b79012dd404b72012dc404b7002adb804b62002d6800b56012d3401b4a006d1801b4586c9f804a7d8689f004a7a0129e404a7801a9d804a7501a9d004a720129c404a7001e9b804a6d8609b004a6a02699804a6502699004a6200297800a5a00295800a5200693804a4d0068f801a3d02a5f80a97d02a5b80396902a588039610025680095600e4e4039310124b40492a00e4a4039280124980692501a490039210161f4028790161d402871006138018420120b4028290160940282100f5bc03d6e00f5b400c6f0031b800c6d0031b003c5f00f17803c5d002dbc00b6b002d9c00b63002d7c00b5b002d5c00b53002d3c00b4d002d2c00b47002d1400b430069bc06a6b01a9a401a6701a98c0aa6100697c07a5b00695c07a5300693c06a4b00691c06a430028fc00a3b0028dc00a3301a5bc0696b01a59c0696301e57c0795b01e55c0795301a53c0694b01a51c069430024fc0093b0024dc0093302a4bc0192b00649c0a92301a1bc0286b01a19c0286301e17c0285b01e15c0285301a13c0284b01a11c028430020fc0083b0020dc0083302a0bc0a82e0060ac0182700a08c0a82203607c0281b03605c0281300f5bc03d6e00f5b400c6f0031b400c6b0031a400c6700319400c6300318400c5f00316c00c5700314c01b6f006db406b6b814da401b67006d96463638e0d8401b5f026d6c01b578dcd4c00b4f002d2c00b47002d0e3326f8c09b406a6b0129a406a67688996292630129862725f02696c09a5789494c00a4f00292c00a4700290e2223f0068ec01a3785c8cc0696f8585ba0f16d01a57e1615e00e56c0395900e54e1015200e5440094f00252c0094a00251c0094600250c0693f0064ec0193700e4cc0692f00e4ac0692700e48c0d86f0161b40286b00a1a4068670161940286300a1840d85f00a16c0985700a14c0084f00212c0084700210ced03f3080f80183b0060dc028332300c86e02f00a0ac3702700a08c0381f00a06c0681700a04c07b6e012d8800b5a002d5803a6e0029a804a6600298800a5e00296800a560029480aa4e00692801a4602a90804a3e00e8e803a3600e8c80396a01e5980a94e00e5080392d00e4a40392500e4840a84e02a1080582d00a0a40582500a08407c7e0131f404c750131c800c6a00319807b76012dd400b6e002da800b66002d880ab5e006d6801b56012d4804b4e012d3403a7d00e9e807a7600e9d40aa5e00e94803a3d00e8e403a3500e8c40797e00e5f40096e0025a8009660025880a95e0065680195600e5480494e00e5280494600e5080493600e4d61413400e4b80392d02a1780a8520120f4028390160d40283100e0740381a00a0640281800e0580581582c0500281101edb804b62002d6800b56012d3401b4a006d1801b4501a9b804a6a01299804a6200297800a5a00295800a5200693801a4a00691801a420068f803a3a00e8e401a360068c801a310068c00396d00e5a80a96600e5940194e0065080393900e4c40392d00e4a40392500e4840184e0061080582d00a0a40582500a08407c7e0131c800c6a00319804c5d00716801c5600715407b7e012de809b76012dc800b6e002da800b66002d8801b5e012d7401b4e006d3403a7d00e9e80aa7600e9d401a5e00694803a4900e90403a3d00e8e403a3500e8c40a97e00e5f40096e0025a8009660025880195e006568019560065480494e00e5280394900e5200494600e5080394100e5000493e00e4f40493c00e4e80393900e4e00493600e4d61213400e4c80393100e4c00392e00e4b40185e0061480483d00a0e40583500a0c40381d00e0680281900a060038160160560a01400a04403d6f00f5b803d6d0031bc00c6b00319c00c6300317c00c5b00316400c5700314c00c51006dbc06b6b026da401b67026d8c0ab61006d7c07b5b006d5c07b53002d3c00b4b002d1c00b430269bc06a6b01a99c09a6301e97c07a5b01e95c07a5300293c00a4b00291c00a4302a8fc01a3b0068dc0aa3300e5bc0996e00e5b40f96c00e57c0695e00e5740094f00252c0094a00251c0094600250c0393f0064ec0193700e4cc0392f00e4ac0392700e48c0986f00a1ac0686700a18c0785f00a16c0785700a14c0084f00212c0084700210c0a83f02a0f80183b0060dc0283302a0c80d82f00a0ac0b82700a08c0381f00a06c0381a00e05c0381600a04c00d6f0035b800d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51006dbc07b6b006d9c07b63006d7c01b5d01ad6c0ab59006d5c01b5501ad4c06b51002d3c00b4b002d1c00b4301e9bc07a6b01e99c07a6301a97c06a5d01a96c04a5901a95c08a5501a94c04a5100293c00a4b00291c00a4302a8fc01a3b0068dc0aa3300e5ac0396a00e5a40396701a598009630025840395701a5580395500253c0094b00251c0094300e4fc0693e0064ec0193700e4cc0393200e4bc0392b00e49c0392301e1bc0286b01e19c0286301a17c0585d00a16c0285901a15c0585500a14c0285100213c0084b00211c0084302a0fc0a83e0060ec0183700a0cc0a83204a0bc0282b02e09c0282300e07c0281b00e05c028130035bc00d6b00359c00d630071bc01c6e0071ac01c6700718c07c6200317c00c5b00316800c5700315800c53006dbc01b6e006dac01b6a006d9c01b6601ed8c06b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e00ed3407a6f02a9ac0aa6701e98c00a5f00296c00a5700294c01a4f02e93401a4b00691c01a4500690c0aa3f0228f40aa3b0128e40aa370228d40aa330128c40396f00e5ac0396700258c0095f00256c0095700254c0194f00652c0194900651c0194300e5040193f0064f40193b0064e4019370064d40393300e4c40392f00e4ac0392700e48c0786f00a1ac0a86700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080a83f02a0f80583d0160f00283b00a0e40a8370160d40283302a0c80283100a0c01082f00a0ac0b82700a08c0381f00a06c0381700a04c07b6e01ed8800b5a002d5808b4d006d2801b46006d1407a6e0129a804a6601e98800a5e00296800a5600294801a4e02293401a3e0068f403a3a0068d801a350068d001a3200e4e40393100e4b40392900e4940392100613801849006108028410461000582d00a0a40582500a08400d6f0035ac00d6700358c01c6f02b1ac01c6701f18c00c5f00316c00c5700314c07b6f01adb804b6b012da808b67012d9807b6301ed8800b5f002d7800b5b002d6800b57002d5800b53002d4808b4f022d3801b4b006d2801b47006d1808b43834d0807a6f01e9b804a6b02299c04a6301e98800a5f00296c00a5a00295c00a5600294c08a4f00692c01a4a00691c01a4601290c03a3f00e8f803a3d00e5bc0396b00e59c0096300257c0095b00255c0095300e53c0194b00651c0394300e4fc0393d00e4ec0393900e4dc0393500e4cc0393100e4bc0392b00e4a40392700e48c0392101e1bc0286b04619c0286300217c0085b00215c0085304213cc004e00612c0184700a10c118420220fc0583d00a0ec028390220dc0583500a0cc028310120bc0282b02209c0282300e07c0281b00e05c0281301edb804b6d012d9404b62002d6800b5601e99804a6500297800a5a00295800a5202a93801a4a00691804a420128f804a3d00e4b40392900e494039210161380a8420120b4058290160940282101edb804b62002d6800b56012d3401b4a006d1801b4501e9b804a6a02699804a6200297800a5a00295800a5200693804a4d0068f801a3d00e4e40393100e4b40392900e49403921006138018490061080584104e100058390120c40482d0160a40582501208400c5f00316c00c5700314c01b5f006d6c01b57006d4c00b4f002d2c00b47002d0c07a5f02a96c0aa5701e94c00a4f00292c00a4700290c01a3f0068ec01a390068dc01a3304e8c40395f00e56c0395700254c0094f00252c0094700250c0193f0064ec019370064cc0392f00e4ac0392700e48c0785f00a16c0a85701e14c0084f0021340084b00211c1084500210c0183f0060f80583d0420bc0b82b02e09c1082300e07c0281b00e05c0381300317c00c5b00315c00c53006d7c0ab5b006d5c07b53002d3c00b4b002d1c00b4301e97e0b25b02e95c07a5300293c00a4b00291c00a4302e8fc01a3b0068de0a23300e57c0395b00e55c0095300253c0094b00251c0094300e4fc0193b0064dc0393300e4bc0392b00e49c0392301617c0285b01615c0585300213c0084b00211c008430160fc0583e0060ec018370160ce090320160bc0582b01609c0582300e07c0281b00e05c038130035bc00d6b00359c00d630071bc0ac6b00719c07c6300317c00c5b00315c00c5301edbe1336b02ed9c07b63002d7c00b5b002d5c00b5302ed3c01b4b006d1e1134300e9bc03a6d00e9ac03a6a00e99e1026600e99400a5f00296c00a5700294c03a4f7d893801a4b00691c03a4300e90803a3f00e8ec03a3700e8cc0396f83c5b80396d00257c0095e00256c0095a00255c0095600254c0095200e53e0e14e00652c0194a00651c0194600e50c0394200e4fc0493e00e4ec0393a00e4de0c13600e4cc0393200e4bc0392e00e4b40786f00a1ad1306700a18c0085f00216c0085700214c1084f2fc1380184b00611c028432281081383f00a0ec0b83700a0cc0382f00a0ac0382700a08c0381f00e0740281b00e0680281900a0600381700e058058158200500281300a04406d6f01b5b806d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51006dbc01b6b006da401b67006d8c01b61006d7c01b5d006d6c01b59006d5c01b55006d4c01b51002d3c00b4b002d1c00b4301e9bc07a6b01e99c07a6301e97c07a5d01e96c04a5901e95c08a5501e94c04a5100293c00a4b00291c00a430068fc01a3b0068dc01a3301a5bc0696d00e5ac0696701a5940196300657c0195d00e56c0395900655c0195500654c0195100253c0094b00251c009430024fc0193b0064dc0193301a4bc0392b01a49c0392301e1bc0286b01e19c0286301e17c0585d00a16c0785a00a1640285801e15c078560161540585400a14c0285100213c0084b00211c008430060fc0183e0060ec018370060cc018320420bc0282b04209c0282300e07c0281b01a05c028130035bc00d6b00359c00d630071bc01c6b00719c01c6300317c00c5b00315c00c5301ad9c09b6601ad9400b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3806b4d0269bc09a6b02699c09a6300297c00a5b00295c00a5300693c01a4b00691c01a4301a8fc06a3d01a8ec04a3901a8dc08a3501a8cc04a3101a5bc0696e00e5ac0196700e58c0996200257c0095b002568009570025580095300253c0194b00651c0194301a4dc0693601a4d40692f00e4ac0692700e48c0986f00a1ac0986700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080683f0160f40283b00a0e4068370160d40283300a0c40d82f00a0ac0d82700a08c0381f00a06c0681700a04c06d6f01b5b806d6d0031bc09c6e0031b414c6c0031ac00c6900319c00c6500318c00c6200318400c6000317c00c5b00315c00c53006dbc01b6d006dac01b69006d9c01b65006d8c01b61006d7c01b5b006d6401b57006d4c01b51002d3c00b4b002d1c00b430269bc08a6d0269ac04a6902699c08a6502698c04a6102697c09a5b02695c09a5300293c00a4b00291c00a430068fc01a3b0068dc01a330065bc0196e0065b40196c0065ac0196900659c0196500e58c0996200e5840695f0265780695d00656c0695701a554039530265480094f00252c0094a00251c0094600250c0093f0064ec019370064cc0692f00e4ac0692700e48c0986f0161b40286b00a1a4098670161940286300a1840985f00a16c0985700a14c0084f00212c0084700210c0183f0060f80183b0060dc018330060c80d82f00a0ac0d82700a08c0381f00a06c0681700a04c00d6f0035ac00d6700358c01c6f0071ac01c6700718c00c5f00316c00c5700314c06b6f01edb806b6d002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e01ad3407a6f01e9ac07a6701e98c00a5f00296c00a5700294c01a4f00692c01a4700690c06a3f01a8f406a3b0128e406a370228d406a330128c40196f00e5ac0696700e58c0095f00256c0095700254c0094f00652c0194700650c0693701a4d80693501a4bc0392b01a49c0392301e1bc0286b01e19c0286300217c0085b00215c0085300613c0184e00612c0184700610c0184201a0fc0583d00a0ec0283901a0dc0583500a0cc0283104a0bc0282b04a09c0282300e07c0281b01a05c028130139f804e7d0035b400d6900359400d610071b401c6900719401c6101edf809b7a026dd807b7201edb80ab6d01edb00ab6a01ada406b6802ad9810b65042d9007b6201ad8406b60002d7800b5a002d5800b52006d3803b4d02a9e804a7902a9d804a7102a9980ba6500693801a420228f404a390228d404a3101e5f80797201a5b40a96a00e5a40396802a5980696501a590039610025680095600652801949006518039410064d8019350124b8049220161b40286901619402861006138018420160f4028390160d40283101f1f809c7a0271d807c720031b800c6a00319800c6200717803c5d02adf804b7d012dd404b72002da800b66012d3404b49012d1404b4102e9d804a750029b800a6a00299800a6200697801a5a00695801a5201a93804a4d01a93004a4a01292404a4804291804a4504291004a4201290404a400128f804a3d02a5f80a9720025a8009660065680195900655803951006518019450124f8049320124b40492a00e4a4039280124980692501a490039210061780185201613402849016114028410120b4028290160940282100a12005844 18 262143 7 127 11 2047 22 4194303
def cc_42_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd14068a0343059b8cccc26600ebde743379f44cf80672151a3e8b8342471a1e2cb0b6540b1a218b04c5805bce25b090b44683b2d0e0eef47406388309e503c241d02001d 0x4a388f48d004b488fcd100aa7c00e9d000a6c8f89922e25c0229300392801a490028288f00900db5c00ad300284801611002b4c0160f0028300035bc00d6b00359c00d630071bc01c6b0271a801c6700719801c6300317c00c5b00315c00c53006dbc01b6e00edac03b6a006d9c01b66006d8c01b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e01ad340aa6f0269ac09a6702a98c00a5f00296c00a5700294c01a4f00692c01a4900691c01a4387c9064523f0228f64323b0128e6412370228d63b2330128c40696f02a5b80396b00259c0396302a5880095f00256c0095a00255c0095600254c0194f01a5340194b00651c0194500650c0693f01a4f40193b0064e4019370064d4019330064c40692f00e4ac0692700e48c0a86f00a1ac0986700a18c0085f00216c0085700214c0184f0061380184b00611c0184300610a3a03f0160f40283b00a0e6390370160d40283300a0c46f02f00a0ac3e02700a08c0381f00a06c0681700a04c03e7e00f9f400d7d0035e400d750035c401c7d0071e401c750071c401c6d01f1a801c6600719409b7e01edf410b7c006db801b6d002d7800b5a002d5800b52006d3807b4d8c89f404a790269d404a7101e8f404a3902e8d404a3101e5f80797d01e5b80396901e588039610025680095601a4f4039390064d4039310161f4028790161d402871006138018420160f4028390160d4028318d51a001c64006db004b68006d9001b6087890004a380228d000b440071f235470006df001b78006dd004b70012db009b6400e4e00693400f9f803e7d0135f804d7d0135f004d6e00f5a803d6601f58800c7d0031e400c750031c400c5d00316400c5500314401b7d01ade401b758d8dc401b5d8d0d6401b5502ed4406a7a0129e406a7801a9d806a7501a9d004a710269a809a6601a95806a5502e8fa1d23201a5f80697d01a5b8039690265880396101a5740395901a554039510025280094601a4b4069250361f40287901a1d40287101617402859016154028513140f80d832022db004b68042d9007b600128e008a34012db809b6a026d9804b62002d7800b5a002d5800b52006d3808b4d02293401a4501a8f401a390068d401a310025680095601a4f40393901a4d403931006138018420160f4028390160d4028310135bc04d6e00f5ac03d6a02359c03d6602358c04d620031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51006dbc09b6b006d9e32363006d7c01b5d022d6e31359006d5c01b55022d4c08b51002d3c00b4b002d1c00b430229bc04a6b0269a808a6702299804a6301a95c06a5601a95400a4f00292c00a4700290c08a3f0228f801a3b0068dc04a338708c80696f00e5ac0096700e58c0695f01a5740395b00e5640695701a5540395300e5440094f00252c0094a00251c0094600250c0693f0064ec0193700e4cc0492f01a4b40392b01a49c0692500e48c0d86f00a1ac0986700a18c0885f0161740285b00a164088570161540285300a1440084f00212c0084700210c1183f3100f80183b0060dc028330460c80482f00a0ac0882700a08c0381f00a06c0681700a04c04b50012d200bb448b897001a5402293001a4800691001a4000a0a22c024002d1001c7c8b91c001b7c006de001b74022dc00583c00a0c004a3802e8d003d6e00f5b400c6d0031a400c6500318401b6d01ada401b658b0d8404a6d0129a404a650029840596d00a5a4059650165840593e8ac4c80686e01a1b40685e00e1640985200e1440084a00211803e7e00f9f400d7d0035e400d750035c401c7d01b1e401c758bd1c404b7d012de804b79012de006b76012dd406b74012da809b6688cd3804b4201a9f804a7d0229f007a6e00e9a803a6601298800a5e00296800a5600294a2d24e00692801a4601290804a3e0128f40697e01a5f40696e00e5a40996200e5840095a0025580493d01a4d40492d00e4a40692500e4840d87d00a1e40687500a1c4c304e0361080482d0120a80282900a0a0048260160962a02400a08407b6a01ed980ab4e02ad0800a6e00e9a800a6601298800a5e00296800a560029480aa4e00692801a4602a90804a3e00e8e803a360128c80796e01e5880095a0025580492d00e4a40492500e4840a84e02a1080582d00a0a40582500a08403e7e00f9f409d7e01f5f62857c0135b804d6d0031f400c790031d400c7100317400c5900315400c51006df409b79006dd40ab71006db401b65006d740ab59006d5407b510229f404a790229d404a7101e9a804a6901e99804a6101e95809a5502a8f80aa3201e5f80797d01e5b80396901e5880396101a5740395901a55403951002528009460161f4028790161d402871016174028590161540285102a0f80a83200f5b803d6d0031b400c6900319400c61006db409b69006d940ab610129b404a6901299404a610165b402969016594059610164f80a93201e1b80786d01e1780385901e148038510021280084600f9f803e7d0035f400d790035d400d710071f409c790071d40ac71012df404b79012dd404b71012db404b6a01ed9804b6502ad3804b420269f804a7d02e9f007a6e0129b400a5e00296800a560029480aa4e00692801a4601290804a3e0128f40797e01e5f40796e00e5a40796200e5840095a0025580492d00e4a40692500e4840587d00a1e40587500a1c40a84e02a1080482d0120a80282900a0a0048260160962602400a08408d7c00a1600585401ade006b740229f003e7e00f9f400d7d0035e400d750035c401c7d0071e401c750071c62437e02edf417b7c01ade808b7901ade006b7602edd406b7402edc808b71022dc007b6e026da809b6601ed8800b5e002d6800b56002d4801b4e012d340ba7e0229f408a7c0129e408a7588c9c804a710129c00aa6e02a98800a5a00295801a4a00692401a4601290401a360068d40a97e02a5f40a96e00e5a40a96200e5840095a0025580693d00e4e40693500e4c40392900e4840587d00a1e40587500a1c40184e0061080583d00a0e40583500a0c401c7c878df004b700129e006a7402699006a4402a5f0069240065000ab6e012d8800b5a002d5804b4d012d2a20346012d1404a6d0129a809a6601299404a4d01292806a4601291406a440068f801a3d02a5b80a9620025680095600e4e4039310124b40492a01249806925 17 131071 7 127 11 2047 22 4194303
def cc_42_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf360f6c5f9641a252c8916420721018a8cab34d20728e0537209390494122648f43e5df8aee016f10b701531126c58c3e62b6d05df826101202060603000042802000002 0x131f404c7a01f1d804c7502b17804c5201edf804b7d002db800b6a002d9800b6202ad7801b5a006d5804b52012d3804b4d01e9f803a7d00e9d403a720029a800a6600e8f403a3900e8d403a3101e5d8039750025b80096d0025b00096a0025980396594c5900096202a5780195a006558039520125380394a012518039420124d8039358a04d00392e00e4b40a85e02a1480483d0120e80283900a0e0048360160d65f03400a0c40381d00a0640581500a04406a6e01e98800a5a00295803a390068c40696600e5940095d0025680095600e55651154006538019420124f80393201a4b80392d0061380184200e074058150129b804a6a01a99804a6200297800a5a00295800a5200693801a4a00691801a420068f803a3a0068d801a3200e5b4039650025680095600e4e40393100e4b40392900e49403921006138018420160b4028290160940282102b1f804c720031a800c6601317401c5a00715801c5501edf804b7a026dd804b72002db800b6a002d9800b62006d7804b5d006d3801b4d02a9f803a7d00e9d403a720029a800a6600e92403a4100e8f403a3a00e8e403a380128d803a359748d003a3195c5d8039750025b80096d0025b00096a00259803965940590009620065780195a006558019520125380394d0125300394a01251803945924510039420124f80393d0124f00393a00e4e4039380124d8039359704d00393200e4c40393000e4b80392d006178018520120f4028390160d40283100e07402819016054028110271a801c66006db801b6a006d9801b62002d7800b5a002d5800b52006d3806b4d006926592410228f404a390228d404a3101a5b8039620025680095600e5340194500e4f4019390064d401931006138018420160f4028390160d40283101a91001c7c9651c008b7c012dc25827c0129e006a740129c007a6c0269900392801a49000d6f0035b800d6d0031bc00c6d0031ac00c6900319c00c6500318c00c6100317c00c5b00315c00c53006dbc01b6d01adac06b69006d9c01b6501ad8e5a361006d7c09b5b006d5c07b53002d3c00b4b002d1c00b4301a9bc08a6d01a9ac04a6901a99c06a6501a98c04a6101e97c09a5b02695c07a5300293c00a4b00291c00a4302e8fc01a3b0068de5723300e5bc0696e00e5b40395f01a5780095b0025640395300e5480395100253c0094b002528009470025180094300e4fc0193b0064dc0393300e4bc0392b00e49c0392301a1bc0586d00a1ac0286901a19c0586500a18c0286101e17c0285b02615c0285300213c0084b00211c008430360fcc903e0060ec0183700a0cc0d8320360bc0282b02e09c0282300e07c0281b00e05c028130035a400d610071b407c6a00719801c65006db801b6d002d7800b5a05ad5800b52006d3807b4d01e8f404a3902e8d404a3100e4f40193900e4d403931006138018420160f4028390160d4028310164f80a932012db404b6a01ed9804b6502ad3804b4201e9b804a6d00297800a5a05a95800a5202a93801a4a00691804a420128f804a3d00e4b40392900e4940392102a1380a8420120b40482a00a0a40282801209805825950090028210035b800d62012da809b6602ed7804b5d012d5404b5202ed3804b4201e9b804a6a02699804a6202e95804a5506a93801a4a00691804a420128f804a3d00e4b40392900e4940392106a138138420120b4028290160940282100e4a4019210060f80183202adb804b62012d680bb56012d3401b4a006d1801b4501e9b804a6a02699804a6205a97804a5a06a95804a5200693804a4d0068f801a3d00e4e40393100e4b40392a00e4a4039280124980392594449003921006138018420120b4028290160940282100317c00c5b02715c00c53006d7c09b5b006d5e55353006d3c1ab4b006d1c16b4302e97c09a5b02695e5325302e93e5224b02e91c16a4302e8fc01a3b0068de5023300e57c0095b00e55c0395300253c0394b00251c0094300e4fc0193b0064dc0393300e4bc0392b00e49c0392303617c0285b02615c0285305a13c0284b06e11c028430420fcc803e0060ec0183700a0cc8e03204e0bc0282b02e09c0282300e07c0281b00e05c028130035bc00d6b00359c00d630071bc01c6b0271a801c6700719801c6300317c00c5b00315c00c53006dbc01b6e026dac06b6a006d9c01b66006d8c01b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e00ed340aa6f0269ac09a6702a98c00a5f00296c00a5700294c01a4f00692c01a4700690c0ba3f0228f410a3b0128e40ba370228d410a330128c40396f02a5b80096b00e59c0396300e5880095f00256c0095a00255c0095600254c0194f00652c0194900651c0194300e5040193f0064f40193b0064e4019370064d40393300e4c40392f00e4ac0392700e48c0a86f00a1ac0986700a18c0085f00216c0085700214c0184f0061380184b00611c018430061081083f0160f40283b00a0e4108370160d40283300a0c41082f00a0ac0b82700a08c0381f00a06c0381700a04c01b5892cd4007b4c934d2008b44012d0004a4802291006a440071ba4b46200316800c56022d3401b450129b809a6a02699804a6200297800a5a00295800a5200693808a4d0068f803a3a0068d801a320025680095600e4e40393100e4b40392900e49403921006138018420160b40282901609402821012db804b62002d6800b56006d2801b460129a809a6600693804a4d0228f804a3d0025680095600e4e40393100e4a403921006138018420120b4058250035bc00d6b00359c00d630071bc09c6b00719e4c46300317c00c5b00315c00c53022dbc04b6e022dac09b6a022d9c06b66012d8c04b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52022d3c08b4e006d2c01b4a006d1c01b46022d0e4a3420229bc04a6b0269a808a6702299804a6300297c00a5b00295c00a5302293c08a4e00692c01a4701290e4924200e8fc03a3e00e8f40396f0025ac0396700e58c0095f00256c0095a00255c0095600254c0394f00652c0194700e50c0393f00e4f40393b00e4e40393700e4d40393300e4c40392f00e4ac0392900e49c0392300e4840d86f00a1ac0986700a18c0085f00216c0085700214c1084f31c1380184b00611c028430461080883f0160f40283b00a0e4088370160d40283300a0c40482f0460b40282b02209c0882500a08c0381f00a06c0381700a04c00d6f0035ac00d6700358c01c6f0271ac01c6798118c00c5f00316c00c5700314c0bb6f026dac09b67978d8c00b5f002d6c00b57002d4c0bb4f006d2c01b4796cd0c03a6f03e9b803a6d00e99c03a6500e98c03a6200297c00a5b00296800a5700295800a5300e93c01a4b00691c03a4300e8fc03a3b00e8dc03a3300e59e5616600e5940095f0025780095d0025700095b002568009570025580395593c550009530025480394f9385380194b006528019470065180394300e5080393f0124f80393b00e4e8039379204d80393300e4c80392f00e4b80392d0361bc0286b02619c0286300217c0085b00215c0085304213cc604e00612c0184700a10c8d04204e0fc0283b02e0dc0283300e0bc0282b00e09c0282300e07c0381d00a06c0281900e05c0581500a04c0281100f9f803e7d0035f400d790035d400d710071f406c7a0071e406c780071d801c750071d009c6a00719801b7e006df401b7c006db803b6a006d9801b62002d7800b5a002d5800b52006d3806b4d8d89f406a7901a9d62f2710069262124102e8f404a3902e8d404a3101a5f80697d02a5f00696e00e5a40996200e5840095a0025580694d0065140693d0064e4019350064c40d87d00a1e40687500a1c40184e0061080583d00a0e40583500a0c63535c012d324424802291240234012d424434c012d0001a5801294008a4400716006c50012d32202500228f23f23001a53001940908130028409008f23d024 17 131071 7 127 11 2047 22 4194303
def cc_42_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d37d2cdb63d78c476781ae8f777dd5b2b7cdd687e4c35b56fedaa6734cdfe8abe0fa369bcef3407264870b95f951c2261844828073b98c24a16e2c2ac604d110734e07dd20ba80081e80020 0xc5f00316c00c5700314c01b5f02ad6c01b5701ed4c00b4f002d2c00b47002d0c04a5f01296c04a5700294c00a4f00292c00a4700290c04a3f0068ec01a370128cc0595f00a56c0595701654c0094f00252c0094700250c0593f0164f80193b0064dc059339fc4c80492f00a4ac0492701248c0785f97c16e2605701e14c0084f00212c0084700210dfa03f0060ec018377c00cc0482f0120ac0482701208c0581f01606c0581701604c00d6f0035ac00d6700358c01c6f02b1ac01c6701f18c00c5f00316c00c5700314c04b6f012db404b6b012da804b67a44d9804b65002d7c00b5b002d5c00b53012d3e7734e006d2c01b47012d0c04b420129be9026e0129b400a5f00297800a5b00296800a5700295800a5300294804a4fa3c93801a4b00692801a4700691804a4301290804a3f0128f804a3d01e5be5e16b89459c0796300257c0095b00255c009537e453c0194b00651def1430124fc0493b0124dc049330124bc0492d0124ac0392901249e8c12501248c0392101e1bc0286b48c19c0286300217c0085b00215c008533c013cd004e00612c0184700a10c900420120fc0283b0120dc028330120bc0482d00a0ac0482a00a0a40282801209c048260160967e02400a08c028210a407c0281b04005c0281301f5bc07d6e01f5b400c6f0031ac00c6700318c00c5f00317400c5b00316400c5700315400c5300314401b6f006dac01b69006d9c01b63006d8401b5f006d7401b5b006d6401b57006d5401b53006d4400b4f002d2c00b47002d0c07a6f01e9b404a6b01e99c08a6500698c01a5f00697404a5b01296401a5700695401a5300694400a4f00292c00a4700290c00a3f0068ec01a370068cc0796f01e5ac0796701e58c0795f01a5740795b00e5640795701a5540795300e5440094f00252c0094700250c0193f0064ec019370064cc0492f0224ac0892701248c0786f00a1ac0786700a18c0785f0161740285b01e1680285900a1600785701e158058550161500285300a1440084f00212c0084700210c0183f0060f80183b0060dc018330060c80482f00a0ac0882700a08c0b81f00a06c1381700a04c00d6f0035ac00d6700358c01c6f0071ac01c6700718c00c5f00316c00c5700314c08b67026d9808b65002d7c00b5e002d7400b5c002d6c00b5a002d5c00b56022d5414b54002d4c00b52006d3c01b4e022d3408a6f0229b804a6b00699c04a6302698800a5f00296c00a5a00295c00a5600294c00a4f00692c01a4700690c08a370228d808a350265bc0996b02659c0996300257c0095b00255c0095300653c0194b00651c019430224fc0693d0224ec039390224dc069350224cc039310124bc0892b02249c049230261bc0286b02619c0286300217c0085b00215c0085300613c0184e00612c0184700610c018420220fc0583d00a0ec028390220dc0583500a0cc028310120bc0282b02209c0282302e07c0281b02e05c028130235bc08d6e0235b400c6f0031b400c6b0031a400c6700319400c6300318400c5f00316c00c5700314c01b6f006db401b6b006da401b67006d9401b63006d8401b5f006d6c01b59006d5c01b53006d4400b4f002d2c00b47002d0c01a6f0069b801a6d0069b001a6b0069a401a6700699404a6302698804a6102297c09a5e02297401a5b02295c08a5501294c09a5200293c00a4b00292800a4700291800a430028fc01a3b0068dc01a330265bc0696d0265ac0396902659c0696502658c0396102657c0995b02655c0995300253c0094b00251c009430064fc0193b0064dc019330124bc0892b02249c049230261bc0586d00a1ac0286902619c0586500a18c0286102617c0285b02615c0285300213c0084b00211c008430060fc0183e0060ec018370060cc018320120bc0282b02209c0282302e07c0281b03605c028130035bc00d6b00359c00d630071bc01c6b00719c01c6300317c00c5b00315c00c5301edbc07b6e01edb400b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3807b4d0069bc04a6b01e99c04a6300297c00a5b00295c00a5300293c01a4b00691c01a4301e8dc07a360228d40796f01e5ac0796701e58c0095f00256c0095700254c0194f00652c0194700650c0793f01a4f40793b00e4e40793701a4d40793300e4c40492f0224ac0892701248c0786f00a1ac0786700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080783f0160f40283b00a0e4078370160d40283300a0c40482f00a0ac0882700a08c0b81f00a06c0b81700a04c04d6f0135b804d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5700315400c53006dbc01b6b006d9c01b63006d7c01b5d006d6c08b5a006d5c01b56006d5401b53002d3c00b4b002d1c00b4301e9bc08a6d0229ac08a6a02299c09a6602299401a6300697c01a5d02296c08a5a00695c01a5600695401a5400694c00a4f00292c00a4700290c01a3f0068f804a3d01e5bc0a96b02a59c0796301e57c0895b00e5640895701e54c0395100253c0094b00251c009430064fc0193b0064dc019330224bc0892b02249c0892301e1bc0286b02a19c0286301e17c0285b02215c0285300213c0084b00211c008430060fc0183e0060ec018370060cc018320220bc0282b02209c0282302e07c0281b02e05c028130035bc00d6b00359c00d630071bc01c6b00719c01c6300317c00c5b00315c00c53006dbc08b6b026da80ab67026d9807b63002d7c00b5b002d5c00b53006d3c01b4e012d3404a6f0229b804a6d00297c00a5b00296800a5700295800a5300693c01a4b00692801a4700691801a430128dc17a360128d40796f02a5ac0a96701e58c0095f00256c0095700254c0194f00652c0194700650c0893f02e4ec0b9370224cc0492f0124ac0392901249c0492300e4840786f00a1ac0a86700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080883f00a0ec1183700a0cc0482f00a0ac0482a01209c0482600a08c0b81f00a06c1381700a04c00d6f0035ac00d6700358c01c6f0071ac01c6700718c00c5f00316c00c5700314c06b6f01adb806b6b026da806b6701ad9806b6301ed8800b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3801b4b006d2801b47006d1801b43006d0808a6f0129ac08a6701298c00a5f00296c00a5700294c00a4f00692c01a4700690c01a3f0068f801a3d0068f001a3b0068e401a370068d403a3300e8c803a3101a5bc0396b01a59c0396300257c0095b00255c0095300653c0194e00652c0194700650c0194201a4fc0693e01a4f40192f00e4ac0892a00e4a40692701a4980392300e4841286f00a1ac1286700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080683f0160f40283b00a0e4068370160d40283300a0c40482f00a0ac0882700a08c0381f00a06c0681700a04c00d6f0035ac00d6700358c01c6f0071ac01c6700718c00c5f00316c00c5700314c17b6f9f0db808b6b9ecda817b679e8d9808b639e4d8800b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3804b4d0229be7826e0129ac08a6701298e7726200297c00a5b00296800a5700295800a5300692c01a4a00692401a4700691801a4301290401a370068d801a3599c5bc0b96b88859c0b96300257c0095b00255c0095300653c0194b00651c019430224fd9913d02e4ec0393902e4de761350224cc039310124bc0892b7184a40892701248d6b12153c1bc0286b48819c0286300217c0085b00215c0085300613c0184e00612c0184700610c018420220fc0583d00a0ec028390460dc0583500a0cc028310120bc0282b02209c0282302e07c0281b04e05c028130135bc04d6e0135b400c6f0031ac00c6700318c00c5f00317400c5b00315c00c5500314c01b6f006dac01b67006d8c01b5f006d7401b5b006d5c01b55006d4c00b4f002d2c00b47002d0c01a6f0129ac04a6a01299c09a6601298c04a5702a95804a5500293c00a4b00291c00a430068fc01a3e0128f40796f02a5ac0a96701e58c0795f02a56c0395902a55c0795300e5440094f00252c0094700250c0193f0064ec019370064cc0492f0124ac0492701248c0786f00a1ac0a86700a18c0785f00a16c0a85700a14c0084f00212c0084700210c0183f0060f80183b0060dc018330060c80482f00a0ac0482700a08c0b81f00a06c1381700a04c04d6f0135b804d6d0031bc00c6d0031ac00c6700319400c6300317c00c5d00316c00c5900315c00c5500314c00c51006dbc01b6b006da401b67006d8c01b61006d7c01b5d006d6c01b59006d5c01b55006d4c01b51002d3c00b4b002d1c00b430069bc04a6b0129a404a6701298c04a6100697c01a5d00696c01a5901295c04a5500694c01a5100293c00a4b00291c00a430068fc01a3b0068dc00a3301e5bc0796d01e5ac079678605940796301e57c0695d01e56c0395901e55c0695501e54c0395100253c0094b00251c009430064fc0193b0064dc019330124bc0492b01249c0492301e1bc0786d00a1ac078674741940286301e17c0585d00a16c0285901e15c0585500a14c0285100213c0084b00211c008430060fc0183e0060ec018370060cc018320120bc0282b01209c028230a007c0281b03c05c028130135bc04d6e0135b400c6f0271b800c6d0531b000c6b0031a400c6700319400c6300318800c6100318000c5f00317400c5b00315c00c5500314c01b6f006db401b6b006da401b67006d9401b63006d8401b5f006d6c01b59006d5c01b53006d4400b4f002d2c00b47002d0c04a6f0269b804a6d0069ac01a6900699c01a6500698c01a6200698401a6001297c09a5e01296c04a5900695c04a5301294804a5101294000a4f00292c00a4a00291c00a4600290c01a3f0068ec01a370028cc0996f01a5b40996b00e5a40996701a5940996300e5840995f9945740995b02655c0995502654c0094f00252c0094700250c0193f0064ec019370064cc0492f0124ac0492701248c0986f0161b40286b00a1a4098670161940286300a1840985f0361740285b02615c0985500a14c0084f00212c0084700210c0183f0060f80183b0060dc018330060c80482f00a0ac0482700a08c0d81f00a06c0d81700a04c00d6f0035ac00d6700358c01c6f0071ac01c6700718c00c5f00316c00c5700314c04b6f012dac04b67012d8c00b5f002d6c00b57002d4c01b4f006d2c01b47002d0c06a6f01a9b806a6b0269a806a6701a99806a6301e98800a5f00297800a5b00296800a5700295800a5300294801a4f00693801a4b00692801a4700691801a4300690801a3f0068f803a3b00e8e803a390068dc01a360068cc01a320068c401a3001a5bc0396b9745a80696701a5980396300257c0095b002568009570025580095300653c0194e00652c0194700650c019420124fc0493e00e4ec039390064dc039330124c8039310124bc0492e0124b41286f00a1ac1286700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080483f00a0ec0483700a0cc0682f0160b40282b00a0a4068270160940282300a0840381f04a0740281b01a05c0681500a04c00d6f0035ac00d6700358c01c6f0071ac01c6700718c00c5f00316c00c5700314c04b6f9d0db804b6b012d9c04b63012d8800b5f002d6c00b5a002d5c00b56002d4c01b4f012d3401b4b006d2801b47006d1801b450129be7326e0129ac04a6a01299e7226601298c04a6200297c00a5e00296c00a5a00295c00a5600294c00a5200693c01a4e01293401a3f0068f801a3d98c5be5b16b85c59e1116300257c0095b00255c0095300653c0194b00651c019430124fc0493b7144e4049370124cc049310124bc0492d0124ac0392901249e7112501248c039215381bc0286b47019c0286300217c0085b00215c0085300613c0184e00612c0184700610c018420120fc0283b0120dc028330120bc0482d00a0ac0282901209c0582500a08c0282109c07c0281b03805c028130035bc00d6b00359c00d630071bc01c6e0071ac01c6700718c07c6200317c00c5b00316800c5700315800c53006dbc01b6e006dac01b6a006d9c01b6600ed8c03b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e01ad3407a6f02a9ac0aa6701e98c00a5f00296c00a5700294c01a4f00692c01a4700690c0aa3f0228f40aa3b0128e40aa370228d40aa330128c40096f00e5ac0696700e58c0095f00256c0095700254c0194f01a5340194b00651c0194500650c0693f01a4f40193b0064e4019370064d4019330064c40692f00e4ac0692700e48c0786f00a1ac0a86700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080a83f0160f40283b00a0e40a8370160d40283300a0c47102f00a0ac4702700a08c0381f00a06c0681700a04c03e7e00f9f400d6d0035a400d6500358401c6d02b1a401c6501f18407b7e012df404b75012dc804b6d012da404b65012d8400b5a002d5807a760129d407a660129940ba6400297800a5a00295800a5202a93801a4a00691804a420128f804a3d01e5e80397901e5d80397101e5980996502a5380a9420124b40392901a494039210161b4028690161940286102a1380a8420120b4028290160940282100f5b803d6d00317416c5900315400c51006d740ab59006d5407b5101e97404a5902295404a5101e5a80396901e5980396101e5580995502a4f80a932016174028590161540285102a0f80a8320139f804e7d0275f807d7d8515f003d6e00f5b409c7e0031f66d47c0031e400c750031c800c710031c000c5d00316400c5500314401b7d026de401b7502adc401b6d006d9401b5d02ad6401b5501ed4407a7e01e9f407a6e0129a407a6201298407a5d01296408a5501294400a4a0029180697d00e5e40697500e5c40796a00e5a40796600e584079560265540a93e02a4c80587d00a1e40587500a1c40585d00a1640585500a1440a83e02a0c803e7e00f9f400d6d0035a400d6500358401c6d02b1a401c6501b18407b7e012dc806b6e012db406b6c012d9404b62012d8404b60002d6800b5602ad3804b4200e9f804a7a01e9d803a7201a99804a6502299000a5e00296800a560029480aa4e00692801a4601290804a3e0128f40797a00e5e40697600e5c40696601a5940694e02a5080493d01a4d40492d00e4a40692500e4840686d00a1a41286500a1840a84e02a1080483d04a0d40482d00a0a40582500a08404e7d00f9e407e7500f9c404d7e0135f404d7c00f5b803d6d0031f400c790031d400c7100317400c5900315400c51006df40ab79006dd40ab71006d740ab59006d5406b5101a9f806a7d01e9b807a6201a97806a5d01a97004a5901a94804a5101a94000a4a0029180aa3e02a8c80697d00e5e40697500e5c40796a00e5a40696600e5840695601a5540693e02a4c80692d01a4940587d00a1e40587500a1c40685d00a1641285500a1440a83e02a0c81282d02e09407b6e012da804b6601ed8800b5e002d6800b56002d4801b4e022d3407a6e01e98800a5a00295808a4d00691406a3d0068e401a350068c40194900e5040693d00e4e40693500e4c40184e0061080583d00a0e40583500a0c404d6f0135b403d6b00f5a408d6701359407d6300f58400c6f0031b400c6b0031a400c6700319400c6300318400c5f00316c00c5700314c01b6f006db408b6b022da401b67006d9408b639a4d8401b5f02ad6c01b5701ed4c00b4f002d2c00b47002d0c06a6f01a9b806a6d01e97c07a5e01296c08a5701294c07a5200293c00a4b00292800a4700291800a430228fc08a3e0068ec01a370128ce6623201a5bc0696d00e5ac0396901a59c0696500e58c0396100257c0395b01a55c0395300253c0094b00251c0094301a4fc0193b0064dc039330124bc0692d00e4ac0692701a494039230221bc0586d00a1ac0286902219c0586500a18c0286101e17c0285b04615c0285300213c0084b00211c008430460fccb03e0060ec0183700a0cc118320120bc1182d00a0ac088270220940282300e07c0281b01a05c0281300f9f803e7d0035b400d6900359400d610071b401c6900719401c6101edf809b7a026dd807b7201adb80ab6d01adb00ab6a022da408b6802ad980bb6505ed9006b62022d8406b60002d7800b5a002d5800b52006d3804b4d01e9f807a720229b40aa6a0129a404a6802a99808a6502299004a6100296800a5600692801a4900691804a410068d801a3502a5e80397902a5d80397102a5980b9650065380194201a4f40393901a4d40393100e4a4039210161b40286901619402861006138018420160f4028390160d40283100f5a403d610031b400c65006db401b650229b804a6d01e97804a5200292800a460068f804a3d00e5a4039610124b4069250060f8018320120b4058250275b80ad6d0271b800c6200317400c55006d6401b5101e9b801a6201296404a5100292800a4600e5a403961026558099550064f801932016174058550060f8018320135b403d6901359403d610031b400c6900319400c61006db401b69006d9401b610129b401a6900699401a6101e97804a5200292800a460125b40396901a5940396102a5680a9560064f8019320161b402869016194028610060f80183200f9f803e7d0035b400d6900359400d610071b401c6900719401c6101edf804b72012db404b6a012da404b6802ad9804b65998d9004b61002d6800b56012d3401b4a006d1801b4501e9f804a7d01e9f004a7a0269d804a759949d004a7201a9b804a6d01a9b004a6a0129a404a6802a99804a6599099004a6201298404a6000297800a5a00295800a5200693804a4d0068f801a3d02a5e80397902a5d80397102a59a571650065380194200e4e4039310124b40392901a494039210161b40286901619402861006138018420120b4028290160940282100f5bc03d6e00f5b400c6f0031ac00c6700318c00c5f00317400c5b00316400c5700315400c5300314401b6f02adac01b6701ed8c01b5f006d740ab5b9bcd6401b57006d5406b5380cd4400b4f002d2c00b47002d0c07a6f9b89ae6c26701e98c06a5f6ac9766b25b0129666a2579a095406a5301294400a4f00292c00a4700290e6723f0068ec01a3798c8cc0396b03e5a80396901a59e1616600e58c0396101a55e161569585540094f00252c0094700250c0693f7dc4f80193b0064dc039337b84c80692f00e4ac0692700e48c0786f00a1ad1406700a18c0685f0161740285b00a164128570161540285300a1440084f00212c0084700210cee03f3280f80183b0060dc0283323c0c87002f00a0ac4002700a08c0381f00a06c0681700a04c07c6a00719801b6e002da801b66002d8800b5e002d6800b56002d4801b4e006d2801b46006d0808a3d0128e408a350128c40796e00e5880095a0025580393d0064e4019350064c40184e0061080583d00a0e40583500a0c400e790039c401d7d01f5e801d760075d401c7e0071f400c6e0031a800c6600318801c5e01f17407b4d012d240bb45012d0407a7e00e9f403a7500e9c800a6a00299803a4d00692403a4500e9040797600e5d40096e0025b40096c0025a80096600e596551640025880195e006568019560065480794600e516611440124f80393a9304d80393200e4b80392d00617801852016134028490161140284100e07402819016054028110169380aa4201e5b80396d00e594039620025680095601e198038650021780085d0021700085a002158038559501500085202a1380184a006118038420120f80383a0120d8038320160b80382a0160980282200e0780381d 19 524287 7 127 11 2047 22 4194303
def cc_42_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x91e2e45059081a07767e869fa007d429d7bb6ab69a7865bdc538ed466f8e9e02d5a47af51e60865290b3c4278a09e0027800980c260009604250109008230208c00230007a24003d 0x716008c5000ed3008a4c0069000b95001a4f00b93004e1429f04c00a1000db5c00ad300285000a1200584400716002c5000ad30028500160f0028300035bc00d6b00359c00d630071bc01c6b0271a801c6700719801c6300317c00c5b00315c00c53006dbc01b6e012dac04b6a006d9c01b66006d8c01b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e022d3408a6f02a9b804a6b00299c04a6302a98800a5f00296c00a5a00295c00a5600294c01a4f02293401a4b00691c01a4500690c08a3f01e8f401a3b0068e401a370068d401a330068c40a96f0265ac0996702a58c0095f00256c0095700254c0194f00652c0194900651c0194302e506a013f01a4f40b93b00e4e69e13701a4d40b93300e4c40492f0224ac0892701248c0a86f00a1ac0986700a18c0085f00216c0085700214c0184f0061380184b0061240184700610c0184200a10495040a740fc0583d00a0ec02839a700dc0583500a0cc028310120bc0282b02209c0282302e07c0281b04e05c028130071b407c6a00719801c65006db801b6d05ad7800b5a002d5800b52006d3807b4d01e8f404a390068d404a3101e4f403939a644d403931006138018420160f4028390160d402831a655f000d7001adf003b7801add00fb700228f004a3001a5f0039700139f804e7d0275f800d7da695f000d790035d400d720035c400d700071f401c790071d401c710071b407c6a00719801c65026df807b7d05edf001b6e006db400b5e002d6800b56002d4801b4e01ed3407a7e01e9f407a6e0129a407a6201298400a5a00295807a3d0128e401a350128c69517d00e5e40997500e5c40793d00e4e69813500e4c40587d00a1e40587500a1c40184e0061080583d00a0e40583500a0c404d6f0135b804d6d0031bc00c6e0031b400c6c01317c04c5e01317400b6f022db800b6b002d9c00b63002d8800b5f002d6c00b57002d4c00b4f002d3400b4b002d1c00b45002d0c01a6f0229ac08a6900699c08a6302a98401a5f01e96c01a5701e94c01a4f01e92c01a4701e90c00a3f0028ec00a370028cc0896f0225ac0896702258c0795f01e56c0795701e54c0794f01e52c0794701e50c0093f0024ec009370024cc0a92f0064ac0192702a48c0886f00a1ac0886700a18c0785f00a16c0785700a14c0784f00a12c0784700a10c0083f0020ec008370020cc0a82f02a0b80182b00609c0282302a0880b81f00a06c0b81700a04c06b7c00ede00bb7401adc00393801a4d004d6f0135b403d6b00f5a406d6701359406d6300f58400c6f0031b400c6b0031a400c6700319400c6300318400c5f00316c00c5700314c01b6f006db406b6b02eda401b67006d9406b6301ad8401b5f026d6c01b57a54d4c00b4f002d2c00b47002d0c06a6f01a9b403a6b00e9a406a6702299404a6300e98408a5f01296c00a5701294c00a4f00292c00a4700290c08a3f0068ec01a370128cc0696701a5980696501a57c0395b0265680695701a5580395300253c0094b00251c0094301a4fc0693e0064ec0193700e4cc0b9320124bc0392b0224a80692701a4980392301a1bc0586d00a1ac0286901a19c0586500a18c0286103617c0285b02615c0285300213c0084b00211c0084304a0fcd403e0060ec0183700a0cc128320120bc0282b02209c0282300e07c0281b00a0640681700a04c028110135bc04d6e0135b400c6faa11b800c6da8d1b000c6b0031a400c6700319400c6300318800c6100318000c5f00316c00c5700314c01b6f006db408b6b9ecda401b67006d96a1363a6cd8401b5f026d6c01b57a5cd4c00b4f002d2c00b47002d0c08a6fa589ba9026d02297e9625e01296c04a5901294e9125201294400a4f00292c00a4a00291c00a4600290c08a3f0068ec01a370128cc0b96fa505b40896b00e5a4089676885940b96300e5866c15f02656c0995702e54c0094f00252c0094700250dfc13f0064ec0193702e4cc0492f0224ac0892701248c0d86f0161b40286b00a1a4088670161940286300a1840d85f00a16c0985700a14c0084f00212c0084700210cf103f34c0f80183b0060dc028332500c80482f00a0ac0882700a08c0b81f00a06c1381700a04c04c5f00316c00c5701314c00b5f002d6c00b57002d4c00b4f002d2c00b47002d0c01a5f02a96c01a5702a94c01a4f01e92c01a4701e90c00a3f0028ec00a370028cc1995f02e56c1995702e54c0794f01e52c0794701e50c0093f0024ec009370024cc0a92f0064ac0192702a48c0d85f00a16c0d85700a14c0784f00a12c0784700a10c0083f0020ec008370020cc0a82f02a0b80182b00609c0282302a0880b81f00a06c0d81700a04c04d6f0135b804d6d0031bc09c6e0031ac00c6700318c00c6200317c00c5b00316400c5700314c00c51006dbc08b6b026da401b67026d8c0ab61006d7c01b5d01ed6c01b57006d5407b53002d3c00b4b002d1c00b430129bc09a6e0129b69226c01297c07a5e01297400a4f00292c00a4a00291c00a4600290c04a3f0068ec01a370128cc0996f0225ac0896702658c0795f01e56c0795701e54c0094f00252c0094700250c0a93f0064ec0193702a4cc0492f0124ac0492701248c0986f00a1ac0886700a18c0785f00a16c0785700a14c0084f00212c0084700210c0a83f02a0f80183b0060dc0283302a0c80482f00a0ac0482a01209c0482600a08c0b81f00a06c0d81700a04c00d6f0035b800d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51006dbc07b6b006d9c07b63006d7c01b5d01ed6c0ab59006d5c01b5501ed4c07b51002d3c00b4b002d1c00b430129ac04a6a0129a404a6701e99800a6300298404a5701e95804a5500293c00a4b00291c00a430128fc08a3e0068ec01a370128cc04a3201e5bc0796b01e59c0796301e57c0695d01e56c0395901e55c0695501e54c0395100253c0094b00251c0094302a4fc0193b0064dc0a9330124bc0492b01249c0492301e1bc0286b01e19c0286301e17c0585d00a16c0285901e15c0585500a14c0285100213c0084b00211c0084302a0fc0a83e0060ec0183700a0cc0a8320120bc0282b01209c0282302e07c0281b02e05c028130035bc00d6b00359c00d630071bc01c6e0071ac01c6700718c07c6200317c00c5b00316800c5700315800c53006dbc01b6e006dac01b6a006d9c01b6601ed8c07b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e012d3404a6f0129ac04a6700298c00a5f00296c00a5700294c01a4f00692c01a4900691c01a4301290401a3f0068f401a3b0068e401a370068d404a330128c40796f02a5ac0a96701e58c0095f00256c0095700254c0194f7ec5340194b00651c0194500650c0a93f01a4f40a93b00e4e40a93701a4d40a93300e4c40492f0124ac0492701248c0786f00a1ac0a86700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080a83f02a0f80583d0160f00283b00a0e40a8370160d40283302a0c80283100a0c00482f00a0ac0482700a08c2a01f00a06c1101700a04c00a5c00649007a6e00e9a803a6601e98800a5e00297400a5c00296800a56a389541da5400294801a4e01a93404a3e00e8e803a360128c80696e01e5880095a0025580694d006528019460065140493e0124c80492d0064a8019290064980192500649001921006138018420160b402829016094028210035bc00d6b00359c00d630071bc0ac6b00719c07c6300317c00c5b00315c00c53012dbc04b6b012d9c00b63002d7c00b5b002d5c00b53012d3c01b4b006d1c04b4301a9bc06a6e00e9ac03a6a01a99c03a6601a98c07a6200297c00a5e00296c00a5a00295c00a5600294c00a5201a93c06a4e00692c01a4a00691c01a4601a90e8d2420128fc04a3e00e8ec03a3a0128dc03a360128cc04a3201a5bc0696e00e5ac0696700e58c0796200257c0095b002568009570025580095301a53c0194b00652801947006518039430124fc0493e00e4ec0493700e4cc049320124bc0492e0124b40786f00a1ac1286700a18c0085f00216c0085700214c1284f3441380184b00611c0284304a1080483f00a0ec0483700a0cc0682f0160b40282b00a0a4068270160940282300a0840381f00a06c0681700a04c0295a02a5580094e0025340193e0164f40292a01249a87019a100440095ca285528914ca1c9528301000a1500282400a15002824a109528312401e1b00286400217282054a041300483c00a0d000c5f00316c00c5700314c01b5f006d6c01b57006d4c00b4f002d2c00b47002d0c04a5f01296c04a5700294c00a4f00292c00a4700290c01a3f0068ec01a370068cc0795f00a56c0a95701e54c0094f0025340094b00251e8b14500250c0193f0064f80593d0124bc0292b01249c0492301e17c0a85b02a15c0785300213c0084b00211c008430060fc0183b0060dc018330120bc0482b01209c04823a2007e8601ba1405e80013 18 262143 7 127 11 2047 22 4194303
def cc_42_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc66031509c42270d86c2426ea3eadb9e7f6f917ce116980481fd08782e5b4d8688956bed4cdc52f084ba051da2391ccafe91f5947c021b4786c81162a039be0989c0346002140001 0x2be34c012d0002a4c00a92005a4400a9000583400a0a005824012d3002b4800ad1002b400228f004a300161300284001609003b4c00ad2002b4400ad001094801a51003b4c00ad2002b4400ad000693c00e4c00584c00a100058140075f407d7a0075d801d750071f802c7a0071d801c720031b800c6a00319800c6200717801c5a00715801c52006df801b7d002db800b6a002d9800b62006d7807b5d00ad3802b4d00ad32bf24d01292405a4501290407a3daf48e6bc23501e8c6bb14d00e5240594500e5040793d0424e6ba13501e4c40587e00a1c80086a0021980185e0061480584e00a1340583e00a0f40583c00a0e40283200a0c40283000a0a80582600a068058160035bc00d6b00359c00d630071bc01c6d0071aed046a00719c01c6600719400c5f00316c00c5700314c01b6f006db801b6d002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4eb40d3407a6fac89ae9726701e98c00a5f00296c00a5700294c01a4f00692c01a4700690c07a3f9e48f6ce23b0128e6cc237b2c8d407a330128c40796f9805ae3716701e58c0095f00256c0095700254c0194f00652c0194700650c0793f80c4f6c613b00e4e6c1137b004d40793300e4c5d512f71c4adac1275b048c0786f00a1ad2906700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080783f0160f40283b00a0e6b90370160d40283300a0c47602f00a0ac6102700a08c2d01f00a06c1401700a04c00d6f0035ac00d6700358c01c6f0071b801c6b00719c01c6301f18800c5f00316c00c5a00315c00c5600314c01b6f006db801b6b006da801b67006d9804b63012d8800b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3807b4d0029bc04a6b02299c04a6300297c00a5b00295c00a5300693c08a4d00692c01a4700691401a430228fc08a3d0068ec01a390068dc01a350068cc01a3101e5bc0a96b02a59c0796300257c0095b00255c0095300653c0194b00651c0194302a4fc0693d02a4ec0393902a4dc0693502a4cc039310124bc0892b02249c0492301e1bc0286b02a19c0286300217c0085b00215c0085300613c0184e00612c0184700610c0184202a0fc0583d00a0ec0283902a0dc0583500a0cc028310120bc0282b02209c0282302e07c0281b04e05c028130135bc04d6e00f5ac03d6a01b59c03d6601b58c04d620031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51006dbc0ab6b006d9c07b63006d7c01b5d01ad6c06b59006d5c01b5501ad4c0bb51002d3c00b4b002d1c00b430029bc04a6b02299c04a6301a97c08a5d01296c03a5901a95c06a5500e94c03a5100293c00a4b00291c00a430228fc01a3b0068dc04a3301a5bc0696e00e5ac0696700e58c0796201a57c0695e01a5740094f00252c0094a00251c0094600250c0693f01a4f80193b0064dc0393302e4c80492f00e4ac0892a01a49c0692600e48c0786f00a1ac1286700a18c0685f0161740285b00a164068570161540285300a1440084f00212c0084700210c1283f37c0f80183b0060dc0283304a0c80482f00a0ac0882700a08c0381f02e0740281b01a05c0681500a04c04d6f0135b804d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51006dbc0ab6b006d9c07b63006d7c01b5d02ad6eb7359006d5c01b5501ed4e79351002d3c00b4b002d1c00b430129aeb126a0129a408a67a5899804a6301298408a57a5895aaf25500293c00a4b00291c00a430228fe7823e0068ec01a370128ce7423201e5bc0b96b89c59c0796301e57dab15d02e56c0395902e55eb615501e54c0395100253c0094b00251c009438084fc0193b0064dc0b9330124bc0892b02249c0492301e1bc0286b49019c0286301e17c0585d00a16c0285904615c0585500a14c0285100213c0084b00211c008433d00fcde03e0060ec0183700a0cc980320120bc0282b02209c0282302e07c0281b04e05c0281301f1a801c66006db800b6a006d9800b62002d7800b5a002d5800b52006d3801b4a006d1801b4201e9b804a6200296800a560128f401a390068d401a3101a4f40393901a4d403931006138018420160f4028390160d402831022d3004b4003e93004a4801a91003a4000e4a0069240039e400e710075f407d7a0075d801d750071f801c7d0031b800c6a00319800c6200717807c5d01edf804b7d012dd404b72002da800b66012d3401b49012d1404b4101e9d804a750029b800a6a00299800a6200697801a5a00695801a5201e91804a45ad091004a3e0128f40794d00e526b314500e5040492d00e4a6ad12500e4840185e0061480584d00a1240584500a1040482d00a0a40582500a08404d6f0135b804d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5700315400c53006dbc07b6b006d9c07b63006d7c07b5b006d5c07b53002d3c00b4b002d1c00b4301299c07a6601299404a5701e95804a55a4895000a4f00292c00a4700290c04a3f02a8f801a3b0068dc04a330128c80796f01e5ac0796701e58c0795f01e56c0795701e54c0094f00252c0094700250c0a93f0064ec0193702a4cc0492f0124ac0492701248c0786f00a1ac0786700a18c0785f00a16c0785700a14c0084f00212c0084700210c0a83f02a0f80183b0060dc0283302a0c80482f00a0ac0482700a08c0b81f00a06c0d81700a04c09c6a00719801b6e006da801b66006d8800b5e002d6800b56002d4801b4e022d3407a6e01298800a5a00295804a4d00691404a3d0068e401a350068c40194902e5040693d00e4e40693500e4c40184e0061240184200a1040d8400160f4028390160d4028310035bc00d6e0035b400c6f0231b800c6d0531b000c6b0031a400c6700319400c6300318800c6100318000c5f00316c00c5700314c01b6f006db408b6b022da401b67006d9408b63ac0d8401b5f026d6c01b5701ed4c00b4f002d2c00b47002d0c04a6f01e9b804a6d01297c07a5e00296c00a5901294c04a5201294400a4f00292c00a4a00291c00a4600290c04a3f0068ec01a370128cc0896f01a5b40896b00e5a40896701a5940896300e5840795f02656c0995701e54c0094f00252c0094700250c0b93f0064ec0193702e4cc0492f0124ac0492701248c0886f0161b40286b00a1a4088670161940286300a1840785f00a16c0985700a14c0084f00212c0084700210c0d83f3740f80183b0060dc028330360c80482f00a0ac0482700a08c0b81f00a06c0b81700a04c00d6f0035ac00d6700358c01c6f0071ac09c6a00719c01c6600718c00c5f00316c00c5700314c01b6f006db809b6b022da801b67006d9801b63006d8800b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3804b4d0129bc0aa6e0029ac04a6701298c04a6200297c00a5b00296800a5700295800a5300693c01a4b00692401a4700690c04a410068fc01a3d0068ec01a390068dc01a350128cc04a3102a5bc0996b02659c0a96300257c0095b00255c0095300653c0194b00651c0194305e4fc0693d05e4ec0393905e4dc0693505e4cc039310124bc0492b01249c0492302a1bc0286b02619c0286300217c0085b00215c0085300613c0184e00612c0184700610c0184205e0fc0583d00a0ec0283905e0dc0583500a0cc028310120bc0282b01209c028230b007c0281b04c05c02813006962ac25001a9300ba4801a91003a4000e5200694401a91001c6eab118800c5a00315803a6e0269a809a6600e98800a5e00296800a5600294801a4e01a93404a3e00e8e803a360128c80095a0025580694d0065140493e0124c80492d0064a4019250064840184e0061080582d00a0a40582500a08400d6f0035ac00d6700358c01c6f0271ac01c67ab518c00c5f00316c00c5700314c04b6f002dac04b67012d8c00b5f002d6c00b57002d4c04b4f006d2c01b47012d0c06a6f00e9b806a6b0269a806a6701a99803a6300e98800a5f00297800a5b00296800a5700295800a5300294806a4f01a93801a4b00692801a4700691806a43aac90804a3f0128f803a3b00e8e804a3700e8d804a330128c80696f00e5ac0996a01a59c0696600e58c0095f00256c0095a00255c0095600254c0694f01a5380194b00651c039437d05080493f0124f80393b0124dc039330124c80492f0124b80492d0361bc0286b02619c0286300217c0085b00215c0085304a13cdc04e00612c0184700a10c128420120fc0283b0120dc0283301a0bc0582d00a0ac0282901a09c0582500a08c0282100e07c1281d00a06c0681701a054028130035bc00d6b00359c00d630071bc09c6b00719eb246300317c00c5b00315c00c53012dbeb136e012db404b67012d9404b63012d8800b5f002d6c00b5a002d5c00b56002d4c04b4f006d2c01b47012d0c04a67abc99804a6500297c00a5e00296c00a5a00295c00a5600294c00a5201293eae24e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f66e16f0265ac0996784c58c0095f00256c0095700254e0114f00652c019477c850c0493f0124ec049370124cc0492f0124b40492b00e4a404927aa84940492300e4840d86f00a1ac0986700a18c0085f00216c0085700214cf304f36c1380184b00611c0284325c1080483f00a0ec0483700a0cc0482f0120b40282b00a0a4048270160940282300a0842b01f00a06c1201700a04c04d6f0135b804d6d0031bc00c6e0031b400c6c00317c04c5b00315c00c53006dbc01b6d022dac08b69006d9c01b65022d8ea2361006d7c09b5b006d5c09b53006d3c16b4b006d1c16b430229bc08a6e0229b408a5f02297804a5b01296404a5302694804a5102293c08a4e00292c00a4700290c00a420228fc01a3b0068dc04a330225bc0b96d0225ac0896902259c0896502258c0b96102657c0995b02655c0995302e53c0b94b02e51c0b94302e4fc0193b0064dc0b9330124bc0892b02249c049230221bc0d86d00a1ac0286902219c0886500a18c0286102617c0285b02615c0285303613c0284b03611c028430360fcda03e0060ec0183700a0cc0d8320120bc0282b02209c0282302e07c0281b02e05c028130160f0028300035b800d620271a801c6600717416c5a00715801c5501edb804b6a012d9807b62006d7801b5d006d3816b4d01e8f404a390228d404a317fc4f403939a9c4d403931006138018420160f4028390160d402831006d7000d6e00358807c6e0131a804c6601f18803c5e00f17401b5d006d5401b4da94d2401b457fcd0408a5d00295407a4d01292408a450129040996a0265980b95a00e5641695600e5441694602e515fe13e02e4c80892a0224980584d00a1240584500a104d803e04e0c80281900a04400c5f01316c00c5700314c01b5f026d6c01b57a68d4c01b4f05ad2c01b47a98d0c08a5f01296c00a5701294c08a4f00292c00a4700290c08a3f0068ec01a370128ce6d15f02656c0995702e54ea414f02e52c1694702e50dfd13f0064ec0193702e4cc0492f0224ac0892701248c0d85f00a16c0985700a14c1b84f00a12c1684700a10cf203f35c0f80183b0060dc028332580c80482f00a0ac0882700a08c0b81f00a06c1381700a04c09c6a00719816c5a00715801b6e012da801b66006d8801b5e002d6800b56002d4801b4e022d3408a6e02698808a5e00294808a4d00691407a3d0068e401a350068c40194902e5040b93d00e4e40b93500e4c40184e0061240184200a1040d8400160f4028390160d4028310139f804e7d0235f800d7da895f000d790035d400d720035c400d700071f408c7a0071e408c780071d801c750071d009c6a00719801b7e006df401b7c006db804b6a006d9801b62002d7800b5a002d5800b52006d3808b4d0229f808a7d02a9f008a6e0129a409a6201298400a5a00295808a4d00691407a3d0068e401a350068c40b97d0225e40897502e5c40194902e5040b93d00e4e40b93500e4c40d87d00a1e40887500a1c40184e0061240184200a1040d8400160f4028390160d40283102ed7003b4c02e5200694404e1400db4c 18 262143 7 127 11 2047 22 4194303
def cc_42_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1a6edb836cefa623a90d8876e03aa199580917348802322519008888346019618cb0061092e448f30006e60006 0x35bc00d6b00359c00d630071bc00c6b00719c01c6300317c00c5b00315c00c53006dbc01b6e006dac01b6a006d9c01b66012d8c04b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b420069bc04a6b0269a808a6702299804a6300297c00a5b00295c00a5300693c01a4e00692c01a4700690c01a420228fc08a3e0228f40a96f0265ac0996702a58c0095f00256c0095700254c0194f00652c0194700650c0893f01a4f40893b00e4e40893701a4d40893300e4c40492f0224ac0892701248c0a86f00a1ac0986700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080883f0160f40283b00a0e4088370160d40283300a0c40482f00a0ac0882700a08c0b81f00a06c0b81700a04c00d6f0035ac00d6700358c01c6f0031ac01c6700718c00c5f00316c00c5700314c01b6f006db801b6b006da801b67006d9803b6300ed8800b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3801b4b006d2801b47006d1801b43006d080aa6f0269ac09a6702a98c00a5f00296c00a5700294c01a4f00692c01a4700690c06a3f0228f406a3b0128e406a3701a8d406a330128c40196f00e5ac0996a01a59c0696600e58c0095f00256c0095700254c0194f0065380194b00651c019430065080693f01a4f80693d01a4bc0392b01a49c0392302a1bc0286b02619c0286300217c0085b00215c0085300613c0184e00612c0184700610c0184201a0fc0583d00a0ec0283901a0dc0583500a0cc0283104a0bc0282b04a09c0282300e07c0281b01a05c028130035bc00d6b00359c00d630071bc01c6e0071b401c6700719401c63b4118800c5f00316c00c5a00315c00c5600314c01b67006d9801b65002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4eb40d340aa6f0269ac09a6702a98c00a5f00296c00a5700294c01a4f00692c01a4700690c09a3f9ec8f40aa3b0128e40aa37b4c8d409a330128c40a96f0265ac0996702a58c0095f00256c0095700254c0194f00652c0194700650c0993f8144f40a93b00e4e40a937b484d40993300e4c5d912f7344adb91275c448c0a86f00a1ac0986700a18c0085f00216c0085700214c0184f0061380184b00611c018430061080983f0160f40283b00a0e40a8370160d40283300a0c47902f00a0ac6602700a08c3001f00a06c1601700a04c00d6f0035ac00d6700358c01c6700719801c6500317c00c5b00315c00c53006dbc01b6e006db400b5f002d6c00b5a002d5c00b56002d4c00b47002d1800b45002d1007a6f01e9ac07a6701e98c00a5f00296c00a5700294c09a4f02692c09a4702690c07a3f01e8ec07a3701e8cc0796f01e5ac0796701e58c0095f00256c0095700254c0994f02652c0994702650c0793f01e4ec0793701e4cdd812f7304adb81275c048c0786f00a1ac0786700a18c0085f00216c0085700214c0984f00a12c0984700a10c0783f00a0ec0783700a0cc0d82f00a0ac0d82700a08c0d81f00a06c0d81700a04c01a58ab094006a4c63492006a4400e902ca14801a51001d7d01f5e801d760075d401c7e0071f400c6e0031a800c6600318801c5e01f17407b7e012dc800b6a002d9801b5e006d4807b4e012d3407b4c012d1404b42012d0404b400069f801a7a01e9d801a720029b800a6a00299800a6200697801a5a00695801a5201e91804a4502291004a3e0128f40794db24526c314501e5040493d6cc4d40492d00e4a6cf12500e4840185e0061480784d00a126bd04500a1040483d18c0d40482d00a0a40582500a08404b4c00ed200bb4401ad000b93801a4d001d7d01f5e801d760075d401c7e0131e801c760071c800c6e0031a800c6600318801c5e00716801c5600714801b7e006df400b6e002da800b66002d8801b5e01ed7404b4e012d3404b4c01e9f807a720029a800a6600697801a5201e93807a4d01e8f807a3d01e8f004a3901e8c804a3101e8c2cd14d00e525b414500e5040793d02e4e6c213501e4c5d712d6c84940185e0061480584d00a1240584500a1040783d00a0e6bc03500a0c47802d18809400d6f0035ac00d6700358c01c6f0071ac01c6700318c00c5f00316c00c5700314c01b6f006db804b6b012da801b67006d9801b63006d8800b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3801b4b006d2801b47006d1801b43006d0807a6f01e9b804a6b00699c04a6301e98800a5f00296c00a5a00295c00a5600294c01a4f00693801a4b00691c01a4300690807a3f01e8f807a3d01e5bc0b96b02e59c0796300257c0095b00255c0095300653c0194b00651c019430224fc0693d0224ec039390224dc069350224cc039310124bc0b92d0224ac089270224940492301e1bc0286b04619c0286300217c0085b00215c0085300613c0184e00612c0184700610c018420220fc0583d00a0ec028390220dc0583500a0cc028310120bc1182d00a0ac088270220940282302e07c0281b02e05c028136c491003a38b288d00494cb205100493c00e4e18d13400e4c001b5892cd4007b4c634d2006b44012d02c824802291001d7d01f5e801d760075d401c7e0071f400c6e0031a800c6600318801c5e01f17407b4db24d240bb4501ed0407a7e00e9c800a6a00299801a5e00694807a4e00e93407a4c00e91403a4200e90403a4000e8e9b02360065f80197a01e5d8019720025b80096a002598009620065780195a0065580195201e5180394501a5100493e00e4eac713600e4c80392e00e4b40185e0061480784d00a1241084500a1040382d0420940381d00a0640581500a04404b4c00ed2010b4401ed02c4248022912c434c012d0010a4c01292006a4400e901af13400e4a006924012d3003b4801ad1010b400228f004a3001a530039406b849001d7d01f5e801d760075d401c7e00f1e801c760071c800c6e0031a800c6600318801c5e00716801c5600714801b7e006df400b6e002da800b66002d8801b5e01ed7403b4e00ed3403b4cb1493404a496d091404a4101e8f6c3239b088d407a3101e5f8079720025a8009660065780195201e5380794d01e4f80693d01a4f00393901e4c80393101e4c1cb12a6b44980185e0061480584d00a1240584500a1040783d00a0e6ba03500a0c42f01d05405400d6f0035ac00d6700358c01c6f0071ac01c6700318c00c5f00316c00c5700314c01b6f006db803b6b00eda801b67006d9801b63006d8800b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3801b4b006d2801b47006d1801b43006d0807a6facc9ae9826701e98c00a5f00296c00a5700294c01a4f00692c01a4700690c06a3f0228f406a3b0128e406a3701a8d406a330128c40696f01a5b80396b00659c0396301e5880095f00256c0095a00255c0095600254c0194f0065380194b00651c019430065080693f01a4f80693d01a4bc0392b7284a80692701a4980392301e1bc0286b04a19c0286300217c0085b00215c0085300613c0184e00612c0184700610c0184201a0fc0583d00a0ec0283901a0dc0583500a0cc0283104a0bc0282b04a09c0282300e07c1281d00a06c0681701a05402813012d3002b4800ad1002b40af892008a44 17 131071 7 127 11 2047 22 4194303
def cur_42 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_42_22 (Nat.sub p 704)) (cc_42_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_42_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_42_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_42_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_42_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_42_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_42_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_42_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_42_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_42_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_42_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_42_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_42_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_42_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_42_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_42_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_42_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_42_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_42_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_42_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_42_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_42_0 p) (Nat.blt p 32)
def f_42 : Nat → Nat × Nat := unpackForestF 0xb491ada44d4016b75cb4db3c92d728eecd29b5ca37ae51ad948d2c769364248b1c9b5724eec249b6234cb091cd848d6b926f5c935ae926d7cd32ba4735d235ae8a6d744d6b906e00b53ad9acd6c554014bf59a44acca2d5518eaa6dd58361aa93355493aab8c756462aad21554494014b74a46ea9c9ad48d0ea56935214fa52365455f2946c74e13fa7c265384de9c07f4e037a51b0d315f299af94c135a51a9d2897a956a74a16d0052bd249b27e6cd3f26e9f92751c9568d4853f125a00a2d12552892994001fa1d2a50006e8002f40a54a049250215281099400139fc994fc090014a73b36e9d9b54ecd9a766c53b26e9d9314ec4d40147f38b6e9c5374e299a7124a00a3398daccc69ae6d8f931a6798d2dcc695e696c331a5598d1fcc8d92644e93226498d1980257e612892446397c1a490d8e5c4692e134921a1caed86588e12c27c95d19c9059a506a72a02494129ca092e5124928233920aa49053a4d69124c6392e31492d0a4948524136004adc2cd8e3947f2234c8e51dc841323946f2023c8f1a24789923d4691e0248e519c720fe3906f0b361859a9c68dc6358e11a35985937c62d8e316b30b26d8aa38c5d1c22a49d15b618ac99454092164c71457c8592fc4c092164a711b7e88d3942c8fe188e5103468623843cdc2186fd0c37c8613f4309f219add0c26c85919c2c578012af0a134821b5c244d20868704266820b741053a0d685041368252dc128ce0906504014004a9becdb9f66d4fb3667d9b13ec9bdf64d6ff35e7f9a93fc579fdaf8fb2677e92e3f4091f64c6fb2357d8b73ec5880127ef9a347cc9a3b6dadf0268f803476db1bb69b9db2dced96677a2fbbd15de84acf41247792dbca959e5048ef25378ab73c4999de496efd6a77e373bc11ddb2a8ee26a76c9b0024cdcf8d6eb45d759a33ac919cf8c6e7a6e74db0b9e999cf49ce794e73ca10024bdbc8d6e445d72123390911c828ce41446f231b78d39bc684de16e70db0b78599bc29cdec6b6f631b7d189bd684de13600495b74d25738d6d6c5d6b5a535ad25ad690d6b466b52535a919b1490d694a6b89c35c4d1ad28cb9c635cdb7354979736d6d424e5cdb534c0f9a36c2d203e68db02e6d999c4bcce24d6701333ada99d284ce0245cdb1ae6d897369cc65726323d32c0d18c8e4ca3786313f3189e991048c83606313b31a9918d498c62725cda1b0ed298768cc394a61ca32e9189858e0ba26f609be304971744d6bf57c5fa302fc1f1744cebe26c5ddba2ee991774b8bc2645dc122e898d7405eba0275cda100249d548d6b6c5d5b4a32dd1a96d288aa463551a72a8939542dcb4361550b32b917d5c8aeae35b58da6ab8d4d5c47cae13e576b52bb5895d8dcae047550aa2b51a95429caab5b55da6aaad4d55064aa01400491a78d65516c29e2554f11fa788cd4b6c2a627c52d19a785553c27ea445551caa2784cd458d29e12f4f095a811a5418d0a03424f093a7d1553d2a89e1230042fa74d712b47e9c34c4ad1da6c5312b46e9a23c4bda225e9912f4b8982344bc922568cd2d6b89593f4ac9b9f0d84f86a693b6349dac9f09b525af87c25f3e1299f08fd2168c8ec70475be23a9f11d4d87c233459b1a2cd65164c68ba7c45d3222c8ccf82da7c15f3e0a99f04fd0c4f88617c430b621b1b50d2d8861543e099a151c4f825e8417c3e095a0cd20ff8e28224e3fdb82011c1004f8802703fda11f049cf94f87c97c3ea369f45b0f92a87c1230042b9ccdb8e66cc7326f399359e55f0e64ce732633991a9cc5bce62ce7625c3a5359d4970e94c673135398979cc49c0107e721552692f9c31b0e12da4d25737c2a93457cdc2cc6e015268ad9a91b8d849e6c04f352361ad1f0d44de6a06d268ab9a24d0d102a4d15333cb31344accd8d44d12732caa93417cc70cc6385431c1313416cc32de6196d30cb193415cc0068600262682997c090b74d65d9242ec1216e98cb70cc5c1622dc131340acaa8d45a4682a8b7964570aa2d657d7c2be3815459cad2b8551632acb51545349a04e541662680f94a198a504c4d01b27d3593e9a8a16c04fa6627d3193405c9b0cc4d85426c1a13404c0107c3da5f1ed2d92b1b0956c03da572480f92405c910483da531ecaf91c5507b2b63d95722c0a0f654c7b25e3d92b2012f90096c848d84206c2012b90295081048402531fda00f649c7c2a83e0141ec918020c8688d63bb461dd230d118c684dc3a3611a1330d0938718d23416f1be388d059c6829e34c6b1ada40d318c6968434125004178651ac6269431348189250c4918328c63024e0c9b5064d885c6942e346126310b51c0494de2bb7c15d2e0929ac53af829c6014cbe09299c514d826374131320989704d4c826124125318924bc4924e193421063488c938416d02146810934084990416841916f0fda40711c43d49c1c3700e6380729f0394e01c3420c8b386cde83229e19c6b0ce318644f40104e0c46b0b92305c518188c61635e061b5854d78186c61437e061a18305b8226c211a7c08d360448cc182cc0f26b07d2e03c98c1829c0cc6b06da403318c196840c1360040f8051ac1528c0146304daf004dac116bc0136303dbf004d0c024d4012620162f80b16c094c002c57019a400c920058a602154009210048e80102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 fullMask g_42 ep_42 724 bds_42 (dagTraceF fullMask rootStock 10 f_42) (cur_42 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_22 : treeBlockF 704 724 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
theorem nj_42_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_42_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_42_1 h1 h2)
theorem nj_42_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_1 (fun _ h1 h2 => treeBlockF_at nb_42_2 h1 h2)
theorem nj_42_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_2 (fun _ h1 h2 => treeBlockF_at nb_42_3 h1 h2)
theorem nj_42_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_3 (fun _ h1 h2 => treeBlockF_at nb_42_4 h1 h2)
theorem nj_42_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_4 (fun _ h1 h2 => treeBlockF_at nb_42_5 h1 h2)
theorem nj_42_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_5 (fun _ h1 h2 => treeBlockF_at nb_42_6 h1 h2)
theorem nj_42_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_6 (fun _ h1 h2 => treeBlockF_at nb_42_7 h1 h2)
theorem nj_42_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_7 (fun _ h1 h2 => treeBlockF_at nb_42_8 h1 h2)
theorem nj_42_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_8 (fun _ h1 h2 => treeBlockF_at nb_42_9 h1 h2)
theorem nj_42_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_9 (fun _ h1 h2 => treeBlockF_at nb_42_10 h1 h2)
theorem nj_42_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_10 (fun _ h1 h2 => treeBlockF_at nb_42_11 h1 h2)
theorem nj_42_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_11 (fun _ h1 h2 => treeBlockF_at nb_42_12 h1 h2)
theorem nj_42_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_12 (fun _ h1 h2 => treeBlockF_at nb_42_13 h1 h2)
theorem nj_42_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_13 (fun _ h1 h2 => treeBlockF_at nb_42_14 h1 h2)
theorem nj_42_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_14 (fun _ h1 h2 => treeBlockF_at nb_42_15 h1 h2)
theorem nj_42_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_15 (fun _ h1 h2 => treeBlockF_at nb_42_16 h1 h2)
theorem nj_42_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_16 (fun _ h1 h2 => treeBlockF_at nb_42_17 h1 h2)
theorem nj_42_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_17 (fun _ h1 h2 => treeBlockF_at nb_42_18 h1 h2)
theorem nj_42_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_18 (fun _ h1 h2 => treeBlockF_at nb_42_19 h1 h2)
theorem nj_42_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_19 (fun _ h1 h2 => treeBlockF_at nb_42_20 h1 h2)
theorem nj_42_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_20 (fun _ h1 h2 => treeBlockF_at nb_42_21 h1 h2)
theorem nj_42_22 : ∀ i, 0 ≤ i → i < 724 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_21 (fun _ h1 h2 => treeBlockF_at nb_42_22 h1 h2)
theorem nc_42 : ∀ i, 0 ≤ i → i < 724 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 724 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := nj_42_22
theorem lb_42 : LowerBin fullMask rootStock g_42 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def wg : List Gate := [⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [8, 1]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [14, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3940606112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241824 * 2 ^ 32 + 3940606112)) (12 - 1) := by
  rw [show canon fullMask (4008241824 * 2 ^ 32 + 3940606112) = g_42 by decide]
  exact lb_42

end PEqualNP.Outside.L_meta_88231

theorem PEqualNP.Outside.L_meta_88231 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3940606112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3940606112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88231.table2_from_lowerBin (4008241824 * 2 ^ 32 + 3940606112) 12 PEqualNP.Outside.L_meta_88231.root_lb PEqualNP.Outside.L_meta_88231.wg 17 rfl PEqualNP.Outside.L_meta_88231.wfits PEqualNP.Outside.L_meta_88231.weval
