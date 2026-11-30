import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86667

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

def m_0 : Nat := 0x2200220022002200
def s_0 : List Nat := [0x200020002000200, 0x220000002200, 0x22002200]
def g_0 : Nat := 0x20002002200
def ep_0 : Nat := 0x200200000000200000020000000000000000000000002000200000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2200220022002200 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2200220022002200 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x2222000022220000
def s_1 : List Nat := [0x202000002020000, 0x22000000220000, 0x22220000]
def g_1 : Nat := 0x2000002220000
def ep_1 : Nat := 0x220000000000000000000000002000000200000000200000200000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x2222000022220000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x2222000022220000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x44444444
def s_2 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_2 : Nat := 0x40444
def ep_2 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x44444444 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xa0a0a0a00000000
def s_4 : List Nat := [0x202020200000000, 0xa000a00000000, 0xa0a00000000]
def g_4 : Nat := 0x2020a00000000
def ep_4 : Nat := 0x208000000000002000800000000000000000000000000020200000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0xa0a0a0a00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xa0a0a0a00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xc0c0c0c
def s_5 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_5 : Nat := 0x4040c
def ep_5 : Nat := 0x4080000000000040008000000000000000000000000000000000000000000040400
theorem epk_5 : ep_5 = edgePack 0xc0c0c0c g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xc0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xc0c0c0c00000000
def s_6 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_6 : Nat := 0x4040c00000000
def ep_6 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_6 : ep_6 = edgePack 0xc0c0c0c00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xcc00cc
def s_7 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_7 : Nat := 0x4004c
def ep_7 : Nat := 0x480000000000000000000000000004000800000000000000000000000000040040
theorem epk_7 : ep_7 = edgePack 0xcc00cc g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xcc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xcc00cc00000000
def s_8 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_8 : Nat := 0x4004c00000000
def ep_8 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_8 : ep_8 = edgePack 0xcc00cc00000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xf000f0000000000
def s_9 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_9 : Nat := 0x100070000000000
def ep_9 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_9 : ep_9 = edgePack 0xf000f0000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcccc
def s_10 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_10 : Nat := 0x44c
def ep_10 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_10 : ep_10 = edgePack 0xcccc g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_10 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 1 bds_10 (dagTraceF m_10 s_10 3 f_10) (cur_10 0) s_10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10 : treeBlockF 0 1 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) i = true := fun _ h1 h2 => treeBlockF_at nb_10 h1 h2
theorem lb_10 : LowerBin m_10 s_10 g_10 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcccc00000000
def s_11 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_11 : Nat := 0x44c00000000
def ep_11 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_11 : ep_11 = edgePack 0xcccc00000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_11 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 1 bds_11 (dagTraceF m_11 s_11 3 f_11) (cur_11 0) s_11 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11 : treeBlockF 0 1 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) i = true := fun _ h1 h2 => treeBlockF_at nb_11 h1 h2
theorem lb_11 : LowerBin m_11 s_11 g_11 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f000000000000
def s_12 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_12 : Nat := 0x107000000000000
def ep_12 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_12 : ep_12 = edgePack 0xf0f000000000000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_12 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 1 bds_12 (dagTraceF m_12 s_12 3 f_12) (cur_12 0) s_12 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12 : treeBlockF 0 1 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12) = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12) i = true := fun _ h1 h2 => treeBlockF_at nb_12 h1 h2
theorem lb_12 : LowerBin m_12 s_12 g_12 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff0000000000
def s_13 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_13 : Nat := 0x170000000000
def ep_13 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_13 : ep_13 = edgePack 0xff0000000000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_13 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 1 bds_13 (dagTraceF m_13 s_13 3 f_13) (cur_13 0) s_13 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13 : treeBlockF 0 1 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13) = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13) i = true := fun _ h1 h2 => treeBlockF_at nb_13 h1 h2
theorem lb_13 : LowerBin m_13 s_13 g_13 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff000000000000
def s_14 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_14 : Nat := 0x17000000000000
def ep_14 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_14 : ep_14 = edgePack 0xff000000000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_14 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 1 bds_14 (dagTraceF m_14 s_14 3 f_14) (cur_14 0) s_14 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14 : treeBlockF 0 1 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14) = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14) i = true := fun _ h1 h2 => treeBlockF_at nb_14 h1 h2
theorem lb_14 : LowerBin m_14 s_14 g_14 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x2222222222222222
def s_15 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_15 : Nat := 0x2020202222222
def ep_15 : Nat := 0x220202000000200000020000002000000200000000202020200000000000000000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0x2222222222222222 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_15 : ∀ b ∈ bds_15, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xa0a0a0a0a0a0a0a
def s_16 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_16 : Nat := 0x2020a0202020a
def ep_16 : Nat := 0x200000000000208000000080002000800000008000000000000000000020200020202000000000000000000
theorem epk_16 : ep_16 = edgePack 0xa0a0a0a0a0a0a0a g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaa00aa00aa00aa00
def s_17 : List Nat := [0x2200220022002200, 0xa000a000a000a00, 0xaa000000aa00, 0xaa00aa00]
def g_17 : Nat := 0x20002002200
def ep_17 : Nat := 0x200200000000200000020000000000000000000000002000200000000000200020022000000000000000000
theorem epk_17 : ep_17 = edgePack 0xaa00aa00aa00aa00 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_17 : ∀ b ∈ bds_17, 0xaa00aa00aa00aa00 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x3300330033003300
def s_18 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_18 : Nat := 0x1100130013003300
def ep_18 : Nat := 0x200200000000200000020000000000000000000000002000200000000000000000000001100100010000000
theorem epk_18 : ep_18 = edgePack 0x3300330033003300 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf000f000f000f00
def s_19 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_19 : Nat := 0x100070003000700
def ep_19 : Nat := 0x200000000000600000004000000000000000000000000000000000001000200030002000100040000000400
theorem epk_19 : ep_19 = edgePack 0xf000f000f000f00 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_19 : ∀ b ∈ bds_19, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xaaaa0000aaaa0000
def s_20 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_20 : Nat := 0x2000002220000
def ep_20 : Nat := 0x220000000000000000000000002000000200000000200000200000000020000022200000000000000000000
theorem epk_20 : ep_20 = edgePack 0xaaaa0000aaaa0000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_20 : ∀ b ∈ bds_20, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0x3333000033330000
def s_21 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_21 : Nat := 0x1113000013330000
def ep_21 : Nat := 0x220000000000000000000000002000000200000000200000200000000000000000000001110000010000000
theorem epk_21 : ep_21 = edgePack 0x3333000033330000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_21 : ∀ b ∈ bds_21, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f00000f0f0000
def s_22 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_22 : Nat := 0x107000003070000
def ep_22 : Nat := 0x200000000000000000000000006000000040000000000000000000001020000030200000104000000040000
theorem epk_22 : ep_22 = edgePack 0xf0f00000f0f0000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff000000ff00
def s_23 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_23 : Nat := 0x170000003700
def ep_23 : Nat := 0x200000000000000000000000000000000000000006000000040000001200000032000000140000000400
theorem epk_23 : ep_23 = edgePack 0xff000000ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 4, g_13)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_23 : ∀ b ∈ bds_23, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff000000ff0000
def s_24 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_24 : Nat := 0x17000000370000
def ep_24 : Nat := 0x20000000000000000000000000000000000000000600000004000000120000003200000014000000040000
theorem epk_24 : ep_24 = edgePack 0xff000000ff0000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_24 : ∀ b ∈ bds_24, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x55555555
def s_25 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_25 : Nat := 0x11151555
def ep_25 : Nat := 0x4400000000000040040000000000004040000000000111010000000000000000000
theorem epk_25 : ep_25 = edgePack 0x55555555 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_25 : ∀ b ∈ bds_25, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xaaaaaaaa
def s_26 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_26 : Nat := 0x222222a
def ep_26 : Nat := 0x20080000000000200008000000000200000800000000022222200000000000000000
theorem epk_26 : ep_26 = edgePack 0xaaaaaaaa g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_26] at hb
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_26_2 (Nat.sub p 64)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 64 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 64 (dagTraceF m_26 s_26 5 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 64 (dagTraceF m_26 s_26 5 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 64 (dagTraceF m_26 s_26 5 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 64 (dagTraceF m_26 s_26 5 f_26) cur_26) i = true := nj_26_1
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xaaaaaaaa00000000
def s_27 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_27 : Nat := 0x2020a00000000
def ep_27 : Nat := 0x2080000000000020008000000000002020a0000000000020200000000000000000000000000
theorem epk_27 : ep_27 = edgePack 0xaaaaaaaa00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_27 : ∀ b ∈ bds_27, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xcccccccc
def s_28 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_28 : Nat := 0x4044c
def ep_28 : Nat := 0x4480000000000040048000000000004040800000000000000000000000000040440
theorem epk_28 : ep_28 = edgePack 0xcccccccc g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7), (m_10, s_10, 4, g_10)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_5
  · exact lb_7
  · exact lb_10
theorem sub_28 : ∀ b ∈ bds_28, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_28_1 (Nat.sub p 32)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 43 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 43 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := nj_28_1
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xcccccccc00000000
def s_29 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_29 : Nat := 0x4044c00000000
def ep_29 : Nat := 0x448000000000004004800000000000404080000000000000000000000000004044000000000
theorem epk_29 : ep_29 = edgePack 0xcccccccc00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_11, s_11, 4, g_11)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_6
  · exact lb_8
  · exact lb_11
theorem sub_29 : ∀ b ∈ bds_29, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_29_1 (Nat.sub p 32)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 43 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 43 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := nj_29_1
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f
def s_30 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_30 : Nat := 0x307070f
def ep_30 : Nat := 0x4080000000000040008000000000000000000000000030202000000000000040400
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 4 f_30) (cur_30 0) s_30 4 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 4 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf0f0f0f0
def s_31 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_31 : Nat := 0x10303070
def ep_31 : Nat := 0x20400000000000200040000000000000000000000000103030200000000010000040
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f0 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_31 : KnownBin bds_31 := by intro b hb; simp [bds_31] at hb
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_31] at hb
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_31] at hb
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_31_2 (Nat.sub p 64)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 64 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 64 (dagTraceF m_31 s_31 5 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 64 (dagTraceF m_31 s_31 5 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 64 (dagTraceF m_31 s_31 5 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 64 (dagTraceF m_31 s_31 5 f_31) cur_31) i = true := nj_31_1
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf0f0f0f00000000
def s_32 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_32 : Nat := 0x107070f00000000
def ep_32 : Nat := 0x608000000000006000800000000000000000000000001020200000000000104040000000000
theorem epk_32 : ep_32 = edgePack 0xf0f0f0f00000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9), (m_12, s_12, 4, g_12)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_6
  · exact lb_9
  · exact lb_12
theorem sub_32 : ∀ b ∈ bds_32, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_32_1 (Nat.sub p 32)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 43 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 43 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 43 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 43 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 43 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 43 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := nj_32_1
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xff00ff
def s_33 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_33 : Nat := 0x37007f
def ep_33 : Nat := 0x480000000000000000000000000004000800000000003200200000000000040040
theorem epk_33 : ep_33 = edgePack 0xff00ff g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_33 : ∀ b ∈ bds_33, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 4 f_33) (cur_33 0) s_33 4 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 4 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff00ff00
def s_34 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_34 : Nat := 0x13003700
def ep_34 : Nat := 0x24000000000000000000000000000200040000000000130032000000000010000400
theorem epk_34 : ep_34 = edgePack 0xff00ff00 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_34 : KnownBin bds_34 := by intro b hb; simp [bds_34] at hb
theorem sub_34 : ∀ b ∈ bds_34, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_34] at hb
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_34] at hb
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_34_2 (Nat.sub p 64)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 64 bds_34 (dagTraceF m_34 s_34 5 f_34) (cur_34 0) s_34 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 64 (dagTraceF m_34 s_34 5 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 64 (dagTraceF m_34 s_34 5 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 64 (dagTraceF m_34 s_34 5 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 64 (dagTraceF m_34 s_34 5 f_34) cur_34) i = true := nj_34_1
theorem lb_34 : LowerBin m_34 s_34 g_34 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff00ff00000000
def s_35 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_35 : Nat := 0x17005f00000000
def ep_35 : Nat := 0x480000000000000000000000000006000a0000000000120000000000000014005000000000
theorem epk_35 : ep_35 = edgePack 0xff00ff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_35 : ∀ b ∈ bds_35, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 4 f_35) (cur_35 0) s_35 4 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 4 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff00ff0000000000
def s_36 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_36 : Nat := 0x1100170000000000
def ep_36 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_36 : ep_36 = edgePack 0xff00ff0000000000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_36 : ∀ b ∈ bds_36, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 4 f_36) (cur_36 0) s_36 4 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 4 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffff
def s_37 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_37 : Nat := 0x377f
def ep_37 : Nat := 0x48000000000000040800000000000032200000000000000440
theorem epk_37 : ep_37 = edgePack 0xffff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_37 : ∀ b ∈ bds_37, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 4 f_37) (cur_37 0) s_37 4 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 4 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffff0000
def s_38 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_38 : Nat := 0x13370000
def ep_38 : Nat := 0x240000000000000204000000000000133200000000000010040000
theorem epk_38 : ep_38 = edgePack 0xffff0000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_38 : KnownBin bds_38 := by intro b hb; simp [bds_38] at hb
theorem sub_38 : ∀ b ∈ bds_38, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_38] at hb
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_38] at hb
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_38_2 (Nat.sub p 64)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 64 bds_38 (dagTraceF m_38 s_38 5 f_38) (cur_38 0) s_38 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 64 (dagTraceF m_38 s_38 5 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 64 (dagTraceF m_38 s_38 5 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 64 (dagTraceF m_38 s_38 5 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 64 (dagTraceF m_38 s_38 5 f_38) cur_38) i = true := nj_38_1
theorem lb_38 : LowerBin m_38 s_38 g_38 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xffff00000000
def s_39 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_39 : Nat := 0x175f00000000
def ep_39 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_39 : ep_39 = edgePack 0xffff00000000 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_39 : ∀ b ∈ bds_39, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_39 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 0 bds_39 (dagTraceF m_39 s_39 4 f_39) (cur_39 0) s_39 4 = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_39 g_39 ep_39 bds_39 0 (dagTraceF m_39 s_39 4 f_39) cur_39 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_39 : LowerBin m_39 s_39 g_39 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xffff000000000000
def s_40 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_40 : Nat := 0x1117000000000000
def ep_40 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_40 : ep_40 = edgePack 0xffff000000000000 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_40 : ∀ b ∈ bds_40, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_40 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 0 bds_40 (dagTraceF m_40 s_40 4 f_40) (cur_40 0) s_40 4 = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_40 g_40 ep_40 bds_40 0 (dagTraceF m_40 s_40 4 f_40) cur_40 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_40 : LowerBin m_40 s_40 g_40 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xaaaaaaaaaaaaaaaa
def s_41 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_41 : Nat := 0x2020a0222222a
def ep_41 : Nat := 0x2202020000002080000200800020008002000080002020a0200000800020200022222200000000000000000
theorem epk_41 : ep_41 = edgePack 0xaaaaaaaaaaaaaaaa g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 6, g_26), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_20, s_20, 5, g_20), (m_15, s_15, 5, g_15), (m_0, s_0, 4, g_0), (m_27, s_27, 5, g_27), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_26
  · exact lb_16
  · exact lb_17
  · exact lb_20
  · exact lb_15
  · exact lb_0
  · exact lb_27
  · exact lb_1
  · exact lb_4
theorem sub_41 : ∀ b ∈ bds_41, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c8046206300318008bc0c5e022c0706206f67b3e79529aa6065241a900540109c084bc4a5a090b4485804280a120509008401420020a0ce5404b4f1e0f0573401540001 0xa4f00494806c4d00093000a48006830022d3808b4207897804a5a0129581d25202293801a4a00691808a420028f800a3a0028d802a320705781a152022528089460644e81813601a4b80692d0021780685201a128008460020b400829002094008210020640081102317c05c5b01715c08c53016d7c02b5b016d5c02b53022d3c08b4e00ad2c08b4700ad0c08b4209897c05a5b01695c2325302293c08a4b02291c08a4300a8fc2223b0848dc02a3300257c0095e00256c0095700254c0695200253c0094b01a52800947002518009430024fc0093e0024f4009370024d40093300a4c80092f0024ac0092700248c0685f07c1780585b012168058570121580685301a1480684f0221380684b006128068470061180684301a108008370020d80083501a0bc0382e01a0ac0682a01a09c1702601a08c0382200207c0081e00a07408b4e00ad0805a5e01296804a5601694808a4e00692801a4602290800a3e00a8e800a360028c80595a0165580894e0225080293e00a4c80292e00a4b40085e0161480082d0020a4008250020840081900204405c5f01716c05c5701714c02b5f00ad6c02b5700ad4c02b4f022d3802b4b00ad1c02b4300ad0805a5f01696c05a5701694c08a4f02292c08a4702290c02a3f00a8ec02a3700a8cc0095f0025780095b00255c009530165480094f00252c0094700250c0093f0024f40093b00a4e8009370024d8009350024bc0092b00249c0092300a17c0585e00a16c0285a00a15c0485600a14c0285200a13c0884e00a12c0184a00a11c0184600a10c028420020fc0083e0020f40282f00e0b80282b00a0a8028270540980282300a0880081f0020780281d02c170058580161500685000a0f00903400a0f0080340020b00092800e8e01223400a1300704400a0f0068380440d00283001a4e00093400a130060440020f0068380020d00083000e8c00094c01a5000084c0021200084400a1000283c0140d00395000217006c5e01b17401b4d022d2401b45022d040b24d00a9240d24500a9040795d01e5540094d00e524009450025040893e01e4c80085e00216406852002144068500021380084d00213000849002114038420021040683a0020d80081e00e04802928012920081240028c00292001a0c00b35e012d6804b56028d4808b4e006d2801b46022d080925e01c94808a4a02291806a3e01a8f40894e0225080093d0024e40093500a4c40612d0144940085e01a1480684a0021180083d0020e4008350020c40082900208408c5f01f16c07c5702314c1335f01ed6c07b57040d4c08b4f022d2c08b47022d0c07a5f00e96c07a5700e94c08a4f02293803a4b02291c03a430229080f23f00e8ec0e23700e8cc0095f0025780095b00255c0095301a5480094f00252c0694a00251c0094600250c0093f0024ec009370024cc0092f0024b80092d00249c0092500248c0392201a17c0c05e01a16c0485a01a15c0485601a14c0685201a13c0884e01a12c0184a01a11c0184601a10c0684201a0fc0283e01a0ec0683a01a0dc0403601a0cc0283200209c008260020940081f0020780381d01ed7804b5a012d5807b52022d3801b4a006d1808b4201e96807a5602293808a4200e8f803a3d0225380394200a4f4009390024d40093100e4a403921002178068520020f4008390020d4008310020a40082101f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5b00e95c03a5300e93c08a4e00e92c03a4700e90c03a4200e8fc03a3b00e8dc03a3300257c0095e00256c0095700254c0695200253c0094b00251c009430024fc0093b0024dc009330024bc0092d0024ac0392a00249c009260024940385f01e1780385b00e168038570121580385300e1480384f0221380384b006128038470061180384300e1080383f00a0f80383b00e0e8038370080d80383300a0c80082f0020b80082d00207c0081e00e0764d34f928d2e443478ecd0e3a24f8dc92e2d24786890dfd23f7e48edf42377c08cde914f79852ddc1476f050d9013f6304ed7d1375cc4cd6912f5784ad031273a848c0084f364138d704b00211ccb0432901080083f1a80ec0083709c0cc0082f0580ac0082705008c0081f00c06c0081700404c0001f 17 131071 7 127 11 2047 22 4194303
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe503ca039407103e103c0077c0e09ec1018202f81de81bc036e16d80db00b601660ec80d900b103600648f23cb410c7c0cf409a882d1048248810022 0x34143d3500d4a0f0540351a0693c5446904d7825ad04b567e6a402d380da500b4601684f8969d92b08a4e114841a8f8351eba13d07272c44d41c98b9129702420217834290184a0108c020f4041c8083501062020a404108293c6a2681a49034922b130096b0c8d4005a02a120030601a06179a82e2500d2a01a4a159202a2346c4bc12968252b342520149c06928052300a420547ccc8e9891b02a32602b4b455844a7089425827ca44c834970692d010bc1a1480c25008460105a020a404128082101032020440e2f88c5b038ae2314f49afe735bc46af78d4c45a781b4b0368e22d0ee92fdb25bac4af4894c452781a4b0348e2290e811fce23b9646f1c8cc04af8095e012b60255c04a9869520129e0253404a58194a0128e0251804a28093f01276024dc04998092f012560249c04918685f840bc1a16c242d06857090ac1a14c34290084f0109c02134341f8283e0d0761a0e8341bb70360d0660a0c834178382e0d0561a0a83413a80260d0460e088040f8081e0303a78170342c078540d0a00e0b0e0120083c070586c090049e02a4c4a4880e0f0d01a0382c0d050900901c1006928012480e0f0c81a0082c0d05002090041002a30012981a500042600848010880e1001c1618024054a0021702e2f06c5d0369a22d240da288b410b4ba16954052682a490148a02904451f05a323c29a0e52500a283941010bc021642c29008510d0a00213804268084c01092021141421008410d074020d8041702822 15 32767 7 127 11 2047 19 524287
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe26da4d81c88c23c20be2ba2a2ca20a20a209669608a68a07e67c17a16896806426405295204a44a042407e060060003 0x1848e3011a0283c0d0717c0d014183605c0d0b01e1503428008140d250024901c1e30034070581a0a2e01203820010880e0b178120382c5c04802d70042e01c6cb48c164db2c1b00096c0d2c15c1b02434048640d0c00e0b168125524ca84880e0b0341453024070400a0f0341c51034050600e0b160120284c720880e0b034144f02407040020d2509001c589a8a1248c004a606940980981a12188220684094078a80d249a20284c700880e0f1481a0282c0d05120090141001b5c8c2b80e540042e01b5c884b80a940042e06c5e0d8ba22d6445a880b4d0169206d1405a0c124d05493149141520b614d072930c5141ca08085e010b21a1480428868500109c021340426008490108a0610804208183a0106c1a8d01c9440124 12 4095 5 31 11 2047 19 524287
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0456002c005781af015c06b805700ac052072400480090011e06380c7008d031a022c1379c209e38106c08988100620003810602001800000000000 0x1c5e01c5d01b5d01b5500b4d01b4900b4500b417d24d02a498024502a417414d039497f145039410085e008590685200851068500084e0084d0084c008490084506842008410083e018320682a008260681a0081601a487a12401a30039207d35e04b5a04b567c35200b4e00b4a00b4601b427b25e7925201a4a01a4601a3e01a3d7813d0393971135039317712d761250085e068520083d008390083500831008290082100b48019486f13401930029207425e04a5a04a567325200a4e00a4a00a4601a4202a3e7223a7123602a327015e6e1520194a019466d13a6c1360192e0192d0085e068520082d008290082500821008190081101c5f01c5b01c5701c53a335fa135b9c3579835301b4f01b4b01b4701b439725f9525b902578c25301a4f01a4b01a4701a438a23f8823b85237812330095f0095e0095b0095700953069520094f0094e0094d009470094500943019420093f0093b0693a0093700936009330092f0092b0692a0092700926009230185f7e05e0185b0185a018570485601853018520084700846008450183f0283e0183b0183a018377503601833018320182f0382e0182b0182a018276b02601823018220081f0081e0181d4105c0585805854068500082406938009340284c3e0440283c068386803402830008440283c3d0340283c3c03400b5c0085c01c6c664606526c642600096c069606306c0486804864068600283c3b034 15 32767 7 127 11 2047 20 1048575
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81a8b05600bc5782a54c896315a284508a10c9cd3906e4dc16d2d04b0940ec1c13623b4610c016211c11002 0xb500085c01c6ca04609f26c9e2600096c069609d06c0186804864018600283c7a0349b2389a23406938009340284c790440283c0183899034018300095c069507405c0185807854018500382c700240081406928009240382c01828960240182000b500085c01c6c944609336c923600096c069609106c0186804864018600382c6f0248f24c8e24406928009240383c6e0340382c018288d0240182006938009340284c770440283c018388b0340183006928009240383c6d0340382c018288902401820009340683801c58874508423006948009448604c0184871044018400283c760340382c6c0240282c83024832348434406928009240282c01828820240182004b500085c04b500085c 11 2047 4 15 11 2047 20 1048575
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb1f5c4d703095c203002c002fc1be06e45b806d43b406c43af0a1a98602141811186061018405d117015810e200fa41c806040060000000 0x1b58b8350bf348b734005a50079500592003b4c04a4c0294c05930b434e05b42bc24eb724204a3d07a35b214e079420293e039390293203931059300492a059260583dad0350082d008250781da7015ba35c04b540082400940b845004a58b725006828b602403938b425001a380393802a38b225001a380293804b5800b5005c59be45105b5e04b5a05b5904b5804b5605b52bd351bb350b934e01b4a01b46b534204a5a04a56b324e05a4203a3e03a3d0495a04956b114e079420293e0293d0292e039290292203921059200085e0085db003d06839a8035068310582dac0250781da601503930ad35003a30039200683005c5908c5100b5e02b5a04b5600b5208b4e01b4a01b4608b4205a5e05a5205a4a08a4606a3e05a3dae13d03939a8135039310592dac1250085e0085d0684a088460283e0283d0282e06829028220582104b5800b5001b48a934002930a735002930029200683007c5908c5100a5e03a5a04a5600a5208a4e01a4a01a4608a4202a3eaa23aa823602a320795e079520794a089460793aa61360692e0692d0085e0085d0684a088460382e0382d0381e06819038120681108b4f04b4bca34904b47c9343c434105a4f04a4b04a4705a43c223f05a3b08a3705a330794f0494b0494707943c013f0793b08937079330592f0792baf127059230084f0084e0084d0883f0683b08837068330582f0682bab027058230781f0681ba5017068130095c069507d05c0185805854018500283c7b0340082406938009340283c01838a203401830 14 16383 6 63 11 2047 20 1048575
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x91c048a0a430520828791bee9dce52c14c5fc1afc056e20b7005ac1a908d4800a40051022820d1e4662d927d30f29878023a041cc08de10405e200008100400000400000 0x94cde1440192803828019280282805c5e00c5d05a5e04a5a04a5605a5200a4e00a4a00a4600a42df23e01a3a01a36dd2320495a049560094a00946dc13e059320392e0392d0485a048560084a00846db03e078320282e0282d0281e0381902812038110581000b4fd834e00b4de924f04a4b04a47e824300a3f00a3b00a3700a330594f0494b04947059430093f0093b0093700933e612f0592be4127059230784f0484b04847078430083f0083b0083700833e202f0782be0027078230581f0781bda0170581304b4f04b4b04b4904b4704b4308b4104a4f04a4b04a4704a4305a3f05a3b05a3705a330494f0494b04947049430793f0793b07937079330592f0592b05927059230084f0084e0084d0683f0683b06837068330582f0582b05827058230681f0681b068170681304c5f04c5b04c5904c5704c5308c5104b5f04b5b04b5704b5305b4f05b4b05b4705b4304a5f04a5b04a5704a5307a4f07a4b07a4707a4305a3f05a3b05a3705a330095f0095e0095d009570095500953049520094f0094b00947009430093f0093b00937009330092f0092b00927009230085700856008550484f0884e0484b0184a048470184604843048420483f0283e0483b0483a048370583604833028320482f0382e0482b0482a048270782604823038220081f0081e0481dd801c05a400093c008340483804c68d646005a300096c0094c069480094406940d504c06848ce044068400283cd20340382ccd02403a30039200683000b5e02b5a00b5600b5208b4e01b4a01b4608b4205a5e05a5205a4a08a4606a3e05a3dd313d03939ce135039310592dd21250085e058520684a008460083e0083d00839008350583200831048300082e00829028220082100b5001b48cf3400483002930029200683000a5e03a5a00a5600a5208a4e01a4a01a4608a4202a3ed023ace23602a320795e079520794a089460793acd1360692e0692d0085e068520684a008460082e0082d00829008250682200821048200081e00819038120081108c5f04c5b08c5904c5708c5308c5105b5f04b5b04b5705b5308b4f05b4b08b4705b4307a5f04a5b04a5707a5308a4f07a4b08a4707a4305a3f07a3bd423705a330095f0095e0095d0095c0095b0495a0095700956009550094f0094e0094b0694a009470094600943069420093f0093e0093b0693a009370093600933059320092f0092e0092b0692a009270092600923069220085f0085e0085d0684f0884e0684b0184a068470184606843068420583f0283e0683b0683a06837d103605833028320682f0382e0682b0682a06827cc02606823038220081f0081e0481d04b4f08b4e04b4d05a4f01a4b01a4705a4304a3f04a3b04a3704a330794f0194b01947079430493f0493b04937049330592f0592b05927059230884f0184b01847068430483704836088350582f0582b05827058230781f0681b078170681301c5d04c5a04c5904c5804c5601c5501b5e01b5d04b4e04b4d05a5d04a5904a5505a5105a4905a4105a3d02a3905a3502a310795d04959049550795107949079410793d0393907935039310085e0085d0884d088450083d01839008350683105b5c01c5804c5005a5005a3007b5c01c5804c50079500793004b4f04b4e04b4d08a4f01a4b05a4901a4705a4305a41c823f05a3bc723705a330894f0194b07949019470794307941c613f0793bc5137079330592f0792bbe127059230884f0884d0184b0184708845068430083f0083d0183b0883700835068330582f0682b08827058230781f0681b088170681305c5908c5105b5e04b5a04b5605b5202b4e02b4d05a5e05a5201a4a02a4901a4602a4101a3601a35b913d03939c3135039310592db31250085e0085d0884d088450883d068390883506831068290582107c5908c5107b5e04b5a04b5607b5203b4e03b4db923d02a39c123502a310795e079520194a03949019460394101936019350792ab11260085e0085d0884d088450883d0683908835068310681906811 17 131071 7 127 11 2047 20 1048575
def cc_41_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb100b081ad86ad80ad80ac82ac80a986a980a588a580a501a4818d2f8d008d008d008d00870c76a14ed0409c321d3200241c2400191619000b1c0b0000160000 0x1f446005c587fa283e48c1fc2980084c7e8203ecd01f4060f9344778a63b44b005240f8028004120125280928cf613e7689900a4b80525a0584e02c213d00900126805b4f02da5816d1c0b68605a4f02d2701692c0b48e05a4302d214048fe00476fc2377b91980a53c052960294a014a3812518052860293f7609f00a4ec0526e029330149900a4bdea25c0292d004278161380b0960084702c218161080107e8403b0041b9240cc0105ef302b00413bc808c0103e0281b0040b80a04c0949404a460151f00a8f40b29c059427809cbbc4c5dc252ed12102c270161080b6bc04b5a025ab016d480569c02b4d02d2f00a9480549202a4100d1e80a8e40346a02a3102caf00e548072920394100c9e80e4e40326a039310149680a4a80524c03925760920161780b0a40083d0341c8020d40d06205c5f02e2d81715c0b8a602b5f02daf00ad6c056ae02b53015a900ad3c0569602b47015a180e97c0b4bc03a5b01d2b80e94c074a403a4f01d2580e91c0748602a3f0151e80a8ec0547402a370151b00e8d5e24680295f02caf00a56c052b402957024ab00a54c052a40294f758a700a52c032940294700ca300a50c052840293f0149f00a4f40525e0392e0149680217c0b0bc0585b0042b81614c0b0a40084f4082580211c8e0860083f0141d8020dc050660082f01c1580209c070460081f0040e80a06c0d032008170040a80a04c0502204c5e0062e812d78036ba00b4e005a5002d180168404a5a00d2c806958034a200a4a005230068d80346a0193d0149c8164d4032620192902c908060f4070720783500c188060a40f04204c5e0062e823170036ba04b5a025ab006d540169400b4600d2f0069740149c00a4a005230029080947c04a3d02c9c8164c40b25a0292902c9280a4840f0720783103c1680e0a40f04a0382102e2f0031740b4bc04a5a0252b0169480149c00a4a005230029080547c02a3d02caf016548012940094600c9d00a4e40326c0293100c93006495be05a038297381280e0840b03adc01502e2f003174036bc04b5a00dab016d480169c00b4a005a3002d080347c01a3d00c9f0164f40325c0192900c9100a485ca07a0183900c1a80e0c40f8bc00c5d03d2f012968094ac07a52005270029280148c00a4201d1f00e8f5be25a029297189280a4840f0bc0785200425002118030740383900c1b00e0c40304c0182503c0d36c0580f8bc00c5d00daf012d68036ac07b52005a7002d280168c00b4200d1f0068f5c227a0193900c9a80a4c40307c0783d00c170060a40304403821 16 65535 7 127 11 2047 21 2097151
def cc_41_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xea05d20730ee502ca018e0ef05dd02b7076e02dc05a03b2056402c40c99e93012602441438a8505060a0414001633aba1964202d4050008040418001 0xd1c00e4e00525005c5e02e29016d780b6a401b4a00da300a968094ad1e24e01526c748f80547a0595a02cab44853a122840293e0149e80a4b807252029220149080a4800b0bc058520341c81a0c405054028268d1a2002910014811a230014a0006d62366a10e34c00da4006d100568002a488c92200e540072500392000d2200a4a005470039245902800a8d0032700192800d1c00a4e00549804b5a025ab00ed380769b1725e8b12900692a2a49201a468a1208068e80547201a3800d1b00a8c40f2b407956898a744850a22274029390149c4404d8052620392e01c96b6c179620a406829034108028e0052710e35c00dac006d50056a001b48869a0430970054a10815c01c900068e00527001b44014900068e0052700292803e2f01f1480f6bc07b5200da5006d180f4b407a56851274249080747c03a3d01cad01255a1029c0394d8389f00e4f40525c039290149100e484052400785e03c2901a0e40d0620381a01c0b3cc8c00129806940004220140d030048f2230034a4002510010995945f02e2d81715ea88a75335fa89af016d6c096b405b57025ab540d4e986a54b34fa21a7504d2c036953e34700da34e0d0e5a68405a5f0152d81e9680b4ae07a5601529ca493e4449c02a4b8f92380a90e3848403a3f01d1f00e8f40f2be0395b02cad01655c0b2ac039538c0a7c3c538072970b14701ca1c185080527e0293e0149e80a4bc0525c0392b01c9480a48c05244039217889000217db40bc0585b0042bb5014d5e0a40084f4282580211c960860083f0041ec140ec0d072008370041ac100cc0d0620082f1081580209c050460081f0700d80205c0702702134780a600a4a1dc248fb240 15 32767 7 127 11 2047 21 2097151
def cc_41_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x842a0c183020817e11f417131c407101c406d11ac266158c3620588060090203e08f803b0cc0b2e08ac32b00ac02b00a810c783000a0800a 0xbad140560871ae006d22746810c25c900ae3f0480010b93f0507d8983e84c27a8a13c24c7c8984ec101f02413145c9d22a494d700349803a3801518450571ee2600292c01c904e40a00104936344025224d4511700a00084c0342000e8d005248b7050034140020923468800a44958a20020925e4a00692c9ba2f4d114a5869b213459992f012968094ad32252871274c49340347c03a3a01d1b0068ca3629b0d145014968064a40524a019216e82f2d41490e0924d04100416cc00a80d05206828970130020940104806821005224ac5125648000a3001498006d62586a10e34c00da4006d100768002a5001ca44a8510052580292000d2200e4a007270029245a02800e8f0096b404b56015a700ad36504bd2725200d254989240348d2524100d1d00e8e40347001a3601d188165680b2ad1314e850a14904e807272039389189b00e4c40525c0292d6e02f2cc1480d052068210052400a5221c6b801b5800daa00ed4003691213408f12e480570072a002920 14 16383 6 63 11 2047 21 2097151
def cc_41_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xcaa3900b1c0e282c3056c36d40d884ad09521264848888f04e475946b0845f04bc04b98140627024e009411280230446004c8090110040c280c18003 0x1f17c0b8b605c5703e29816d7c0f6bc02b5b02dab80ad4c0f6a56734f015a5d94d1c0568603a5f01d2d80e968074ae05a5601d2980e93ec649c03a4b01d2380e90c0748402a3f0151f00e8f40746e03a350151980a8c8072be0795e01cad80e568072ae0495601ca980e5480729f6014e01ca58065280728e0194601ca180e5080726f5f13601c9a80a4bc0525c0292d0042f81e1780b0b60085703c2981e1480109e8804b0042393810c0107e2203b0041b80a0cc0105e0382b0041380e08c0103e0081d01c0d81a0640102e0081501c0980e0440d0500082400da60069000728001a40014a0006d72ba6b15c35400da8006d226e68002a58ad92a016900072b15a15403ca00164817e0a001b50025a00020f00d06004b409b12000e8c00726004b409a92000a8c00526004b68a79b0006d62686a14934cac1a455cd126468005a50015245589100f2a003948aa8a20164817c0c005b68a71b0012d500f4a803a3c02caa00a4f00b240068380041a01717a9c8ba01b4da91a4806d169268204a5a0252b01e9180b48b2823e02d19012568092ac0594602ca2c5c4f80f2640292e01c9480a488072420592002c2f0161480109a068490042281a1069c8d805c6403db200ed300949802a3c01d1a016590052980593001c9400a4917a0c005b5000d2201e5400b26000a5402c982f01400b8b34f45102dae812d68096ac05b55939a7016d080b4bd4e25da69270069280348d322420151f0128f40747403a3603d1a80e8d0054640795d024ad0125580b2ab1614e03ca100a4f8072720293201c988164c00525a0492a01c948164980524a0292401c908161780b0b2058526b028aec1400105a068290041281a086866b13135000da246491254289011205d028002932344792b24c0051e528d78096b404b56a49a9508d3a6269b48236a391ad184da8a26adf05e5c8290020f40d0720083503418cf09100d05000824a1a2e0071524c6b94224c0151e00e8d22a2b90013001c9400a490036b13d3507f890006d2276680fd120 15 32767 7 127 11 2047 21 2097151
def cc_41_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x87cf3a92dd302e40b72003723d9d38cd8266c030269575480573fc09d650cb406580328098224c10060802e048cf4467002f0917800aa24540220140fc087e001f40001f 0x18335e025ad012d5b046a401b4e00da5006d18036858125ebf9290069280348c01a3600d1a806538032850e13d0149cd144d4052636c12d86092b84178110a40083d0341c8020d40d062088290441080717c038bc01c5b0262d00715c038ac01c53c5229006d7c036b601b5700da9806d3c0369c01b4dc492f81e96c0f4af8425300d27df89340349601a4900d238069140348602a4100d1f8068ec0346e01a3303caf80e56c0f2ae0395300ca780653af029a0193f00c9f0064ec032720193300c9900e4c6d425e0392b8589380e48c010bee005e03c2d80215c110a6088520042780213403096018490042380211403086068410041f8060ec0106e01833004178220ac0104e088230040f82206c0102e038130040a00e922f84890a234870a600a52005288039400149e5dc4d0110300081400e2a0069521248803a38bd11a00a532ec2880293c01c9c5084d005260088380041a0220600102807b5e025ad012d580f6a401b4e01da6c388f405473472350151881e578072a40194a00ca4806518072820193600c9a80e4aa1024c0785e03c290020f40d07200835034188220640702200a3801c9c01ed78096b404b5603da9438d380369401b46a11a101e9680f4ad7724ebb12100e8f80747a0293d00c9c80a4d4032620392901c9081e1780f0a40083d0341c8020d40d06201b4f03da5806d1c0f68607a4f03d2581e91c0f48608a3f00d1d8068dc114660394f01ca580e51c072860393f00c9d8064dc072660392f01c9580e49c072460684f03c2701a12c0d08e068430342101a0fc03076008370341981a0bc0d056068270341180e07c070360081700c0980717c0f8bc07c5b00e2b81f14c0f8a407b5f03dad81ed5c0f6a77b34f00da5806d1ef268603a5f03d2f00e96c074ae03a5301d2900e93c0749a01a4b00d2500691c0348c03a4501d1f80e8ec0747403a378311b00e8cc072be0795e01cad80e568072ae0495601ca980e5480729f7814e01ca680e4fc0527c0393b01c9d00e4deea26c03933014990064bc0325c0192d0042f81e1780f0b60085703c2981e1480109e0184b0042382210c0107e0883b0041b8220cc0105e0382b0441480209c07046038210040f802074070360381a0340cdd00600102e038160040a80205007026038110151e012d68096ac02b4e015a6816978054a401a4a00d235c88d80546a0595e02ca900e4e407262029268f0928161780b0a406829014108171780b8a405b5e025ad012d580b6a402b4e015a680a9240548201a3d0151c8068d4054620595e02ca95b8536d628b0e13d00c9cd144d4032620292a014930161780b0a40084d004228020f40d0720083503418802d10056916f344b712e0069521c49801a4800d2200a902102496c35c015a8514970034b001a54015285ac930034880394002e2f81716c0b8ae05c53015af80ad6c056b402b5702dab00ad4c0569f7134e015a580ad1c0568602b420152f816978054b602a5a0152b812958054a602a5201527dc09380549601a4a015238069180548602a420151f80a8f80547a0595f02caf00e56c0b2ae0395302ca95b453c072976a14701ca180a4ec05274039390149b80a4d805266029310149380a49abe24a0085f02c2f01616c010ae0585302c2900213d1409600847280218020fc0507600837014198020bc0105a0282b0341480209c0104a028230141080207c1e0360081701c0980e922d04896215c00caa438530032900194401ca04784d0056816625c01d2851c570032b00195401ca85845300328803a3c025ad012d580769c03b4d03d2f01e9480547202a3103caf00e5480329401946b209b00e4d61024c0392503c2f01e1480d03203811005a201f1780f8a407b5e025ad012d580f6a403b4e01da681e9780f4a56224db0922c388f4034734723500d1880e524072820193d0149c8064d4052620392d01c9281e1780f0a40084d004228020f40d0720083503418816d78096b404b5602da9438d380369401b46a11a100a9680b4ad1e24e0152100e8f80547a0395a02cab420538072840293e0149e80a4b807252029220149080a4800b0bc058520041e81a0e40106a06831 17 131071 7 127 11 2047 21 2097151
def cc_41_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe181d39cd380d282d182ce07cd81c119c100bf83bf80bf80ba8ab01587d171ac5ea648ac20511d850d210a060981090109000685018a01010100008100800001 0x412691178098b404c56d1a29006d340769201b4501da0e8897b404a54824e87126e7c8fb3c4640194d014a4806514052836f12d8c892b8c179820a40084d034248021140d0820082d00412e709300104802a380049c00ad23366896e25c87126668490110500082401d1e00f178078ba01b4d03da501ed180368b9825d0252d0129580f4aa01a4d025250129180348a01a4401d1f00e8f62e29a079450149480a4840f0bc078520342481a1040b47002938014980129280948c03a3e01d1ee504e726262059290149081e1380f08404b5a025ab00ed380769a02a390151881e578072ba0194a00ca36584d80726a0392d01c956544980724b9212403c2f01e1480d0320381100e2f81f16c038afbb453dd1afedcd780f6b604b5a03dab812d5b6a6a7b135201da780ed380769bb025f03d2d81e95f584a7ab24f00d2580691f54487a823fa211ee988ec05473a5237ce91ae648cc054620795fcb8af00e56c0f2ae03953c88a900652c032940394900ca3806518072860394100c9b8064d80326b6d12f01c95d8c4aa3024f0f12601c9180217dc40bc0785b0042b82214d800a40084f00c2580211c110860083f0041e8220ec0d072008370041a8220cc0d0620082f0441580209c110460081f0440d8220640102e0381304408806d3c0369c01b4b00da3806d0c0b68402a4f0152580a91c0548601a3f00d1d8068dc034660394f01ca580e51c072860193f00c9d8064dc032660292f0149580a49c052460084f02c2701612c0108e0584302c210020fc030760083700c198020bc05056008270141180207c070360081701c0981ed78096b404b5603da9006d380369401b4600da101e9780f4b407a5603d290069380349401a4600d210068f80347a0194e00ca100a4f4072720293501c9880e4b4072520392501c9081e1780f0a40083d0341c8020d40d0620082d044148020941104201b4f00da5806d1c0368607a4f03d2581e91c0f48601a3f00d1d8068dc034660394f01ca580e51c072860193f00c9f0064ec0326e0193300c9900e4bc072560392701c9180213c0f09c0784b0042381e10c0f0840083f00c1d8020dc030660082f0441580209c110460081f01c0d80205c0702601c5f00e2f00716c038ae01c5303e2901ed7c0f6b607b5703da9806d3c0369601b4700da180e97c074b603a5701d2980693c0349c03a4d00d238069140348601a4201d1f80e8ec0746e03a3300caf81e578032b60195a00cab812558032a60195200ca38065180328a0193f0149f0064f71e2780193b00c9d0064df1c26c01935c689a0064cc032640192f01c970064b4010be0785e03c2d80215c0f0a6078520042780612c0108e018430041f8220ec0106e088330041780e0ac0104e038230040f80207403036068190040b802054030260181100da8012d00072600083c03418007174038aa01b5e00dae806d380369401b4600da101e967104a38223d0151ce2c8d4054620795d03caa806538032920194201ca081e4f4072720793501c9881e1780f0b207852044288221400107a068390041a81a0c4038b805c5800e2a6091430249802a4000d2200a4c0098b18024c0152000a5030c26004d68c42b05fcd70056a18725c00d2c006950054a003928c289200a5200348980124 16 65535 7 127 11 2047 21 2097151
def cc_41_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x87006f3045d3408a3d073c813b822e9a2e012b062a812a802a0121121c891c011b811a03158911090b8b0b010885080105060206020001810101010000810001 0xf69e04b4b025a381ed0c0f49e04a4b0252381e90f9447fc923be291bf008cc0729e0394b01ca500e51c0928c0394301c9fe484f8072760393701c9980e4c80725e0592e01c9580e49c07246039220042781e138090960084703c2181e1080107e8e03b0041b9500cc0105fbf02b00413ef808c0103e0381b0040b80e04c0f8be04c5b0262b81f14c0b6be04b5b025ab816d4fb269e05b4bea9a3816d0c074be03a5d01d2d80e968074ae04a5601d2a80e93f2249c03a4b01d2380e90c0748403a3f02d1f00e8ec0746e03a3301d1900e57c0f2bc0395d01ca7f4c538072960194a01ca3806518072860394201c9f80a4f80727bd213c01c9d80e4e80726fcc13601c9aef44d0072660293201c9780e4b80725a0085f03c2f01216c010ae0785303c2900213d1809600847290218020fc460760083702c198020bc070560082701c1180207c0103a0381b0340c80205c0102a0381301c08ee51b0098c803c5c025a600ed200768807b4001c9c6d84d0110c007b68da1b0012d50076999816c00cae00e540016a801b4c01ca001f17b688ba07b59dc9a8806d340769201b4501da0e9093405493b82450152081e5740f2aa0194d01ca4806514072820393901c9881e1780f0a40084d034248021140d08200a38da23601f190078b807b5c025a66d84d0016a800a3c03daf6d0d740f69c07b4da491e80a8e76646a02a3101ca480e5076426c0793503c2f01e1480107a068390041a81a0c7486b805b5802daa524d4005471a22348b8ae00e5400f25002a38014a400a8e34246801938015a4680d135e49802a48d712200a9000f27003928d689200ad300769002b44871a000a9233e48803938d489a44c490056919e3448712600a9200748802a408909a00e4a33424808828004120028e2366b802b4cd3924520913522699c234d39a600ad028e4891113401c94006490056b94823ccd91800e560032a9101240149c012d234224800a4c 16 65535 7 127 11 2047 21 2097151
def cc_41_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x99ae84aa58595781570152895201518151014c0a4c003f1a2a2a298127842603260023850c2f0c000b0209830901090008810507050005000402040001060002 0x4b4f025a5812d1c0968602a4f0152580a91c0548602a3f0151d80a8dc054660494f024a700e52c0928e03943024a101e4fc072760793701c9980a4bc052560292a0149380a498052460084f0242701212c0108e04843024210020fd24076008372c0198020bc05056008270141180207c0f0360081701c09812d3c0969604b47025a181293c0949604a47025218168fc0b47605a3702d1981253c072960494701ca181e4fc072760793701c998164bc072560592701c9180213c0109c0384b0242381210c010840683f0341d81a0dc0d0660582f02c1581609c0b0460081f0340d81a05c0702603c5f01e2f00f174096be04b5e00daef94d70096b604b59025ab806d54096a604b52f21a8f80d400969e04b4b025a3812d0c094be04a5e02d2ef7c970094b602a590252b812954094a604a5201528f789400949e04a4b0252381290c0b47e05a3b02d1b8168cc092be0495e03cae81253c0929c0394b01ca480e50c092840394103c9f80e4ec0f26e0393302c9780e4ac0b2540592702c9300e48c010be0485e0042e802170090b6048590042b802154090a60485203428f741400109e0484e0242580211c09086048420041fa400ec0106e56033004178160ac0104e058230040f81e06c0102e03813e589200a8e007491db24402d1e74453007291da14401ca000a4f39e26801944e389200a90009ad1d8560eb92e00e943ac2b80195800caa00e54005279cd13403e2f01f1480f6bc01b5a00dab01ed480769c03b4de891e80a8e7a846a02a3101ca480e5040327a0393900c9a80e4c40f0bc07852004268021140107a068390041a81a0c40b69e04b4b025a3816d0c0549e02a4b0152380a90c0547e02a3b0151b80a8cc0729e0394b01ca380e50c0727e0393b01c9b80e4cc0525e0292b0149380a48c0109e0584e0242580211c0b086058420041fa3c0ec0106e550330041780a0ac0104e028230040f80e06c0102e0381301c9c738d100746806828004120068e007271cb1340262c00e9039c461c714c01ca0016d78056b402b5602da9744d380369401b46e81a1016978094b404a5602d2973c9380b495cd24602d2100e8f80747a0395a024ab654538072840293e0149e80e4e40526a0393201c9880e4c00525c0392d02c9600e4a40724a0292201c9080e4800b0bc058520041e81a0e40106a06831004168940a40104a0582101c9c72c4d3282980392802c927109038646004c58e42287088c38e298039400042671810388681c3030e11a264c5300525803920e0814002090070581b024 16 65535 7 127 11 2047 21 2097151
def cc_41_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8181dddd171eb1b4a667ab176515ce15632158a05539e4b92d201c44c68fe2a34b5cd28034804cd8933600cd0132818a2cf24e787eaa15944412a0b4a02d000b4002c02054b8002a 0x3a487fc9116215c438531771340220600081400717c05c5b00715e19453860d7e1535e016d6c04b5a016d5c04b5684cd4e0f35200ad3c02b4e00ad3405a5f83497802a5b01695c02a5381c94801a4b00692802a4900691c01a4600a90c02a410068dc01a360068d5ed15f01656c0595776454dab14f00652c019475ec50e0613f5104f60413b00e4e6031378044d5fe13300e4c40292f5c44b56712b4a449d2212500a48c0085f3981780585b00215c088533081480084f00612c0084702210c0083f0020f40883b01a0e4008370020d40883301a0c40082f0220ac0882900209c028230220840081f02206c0081702204c01b4f006d3801b4b006d1c01b43016d0802a4f00a92c02a4700a90c01a3f0068ec01a370068cc0394f00e52c0394700e50c0193f0064ec019370064cc0292f00a4ac0292700a48c0084f0161380584b00211c058430161080083f0060ec008370060cc0082f00a0ac0082700a08c0081f00e06c0081700e04c01b4e006d0805a5e01296804a5601694801a4e00692801a4600690802a3e00a8e802a3600a8c80595e016568059560165480194e006528019460065080293e00a4e80293600a4c80192e0064b40585e0161480082d01a0a40082501a0840081d0220640081502204401b4f006d2c01b47006d0c02a4f00a92c02a4700a90c01a3f0068f801a3b0068dc01a330068c80594f01652c0594701650c0193f0064ec019370064cc0292f00a4ac0292700a48c0084f0161380584b00211c058430161080083f0060ec008370060cc0082f00a0ac0082700a08c0081f02206c0081702204c01c5f00717801c5b00715c01c5301714802b5f00ad6c02b5700ad4c01b4f006d3802b4d006d1c01b45006d0c01b4200697c05a5e00696c01a5a00695c04a5600694c01a5200691c01a4600691401a3f00a8f801a3d01657c0595b01655c0595300653c0194b00651c0194300a4fc0293b00a4dc029330064bc0192d0064ac0192a00e4a5fc12800649c019267ec495fa12400648c0192100217c0585e01616c0085701614c0585200213c0184b00211c018430020fc0283b0020dc028330020bc0082d0060ac0682900209c0082500608c0182100207c0881b00205c08813006d4004b4000a8c00083c01a0c001c5d00715401b5e006d7401b4e006d2801b46006d0805a5d01695401a4e00692401a4200a90405a3d00a8e405a3500a8c405959760545ec13d00e4e5f813500e4c40585e01616405852022144088500020f4068390020d40683100a921f645e01316804c567b114801b4d006d2401b45006d050e24d00a9254724500a90401a3e0068c9eb15e75c548019460065140193a0064d96612a480498e505e0221480084d01a1240084501a1040881902204401c5f00717801c5b01316801c5700715801c537dd14801b5f006d6c01b57006d4c01b4f006d3801b4d01697c02a5b01695c02a5300693c01a4e7cc93401a3f0068f801a3b0068e401a330068c802a317a857c0595b01655dd515300653df514d00652c0194900651c0194500650c039410064fc0193b0064dc0193300a4bd6512b47c49c0292300217ce405e01616c0085702214c0885200213c0084d00612c0184900211c0084500610c068410020fc0183b0020dc018330020bc0882b00209c0282300207c0881b00205c08813016d7804b5a012d5805b52006d3802b4d01697802a5200692801a4900691802a410068d801a354384f4039395144d40393100a4b51e125016178058520020f4068390020d4068310220a40282101697804a5a01295805a5243893801a4a006919422420068f802a3a00a8d801a32016568059566685397a14200a4f80293200a4b80292d016178058520020b40682900209406821006d3c05b4b006d1c05b4300a93c02a4b00a91c02a4300a8fc01a3b0068dc02a3301653c0594b01651c059430224fc0193b0064dc0893300a4bc0292b00a49c0292301613c0584e01612c0584701610c0584201a0fc0183b0020dc0683300a0bc0282b00209c0182301a07c0681b01a05c0681300717c05c5e01716c01c5701714c05c5200ad7c05b5e00ad6c02b5700ad4c02b5200ad3c02b4d006d2c01b4a006d1c01b4600ad1402a5f01697802a5b00a96802a5701295802a5300a94802a4f7cc93802a4d0068fc01a3e0068f40595f01656c0595701654daa14f00652c019475e450c0293f00a4f40293b00a4dd1c13500a4cc0292f00a4b40292b00e4a4029277c84940292300a4840085f0161780585b00215c058530161480084f00612c0084702210c0083f00a0ec088390020dc0283300a0c40082f0020b40282b00a0a8068297c40a00082700a098008250020900282300a0840081f02206c0081702204c04a487bcd7007b5801ed51493504a097002a5000e4e1ee1340164b001b4400717007c58007151ec4507ac5300394000f17c03c5e00f17407b5f012d6c04b5701ed4c07b4f006d3407b4b01ed2407b47006d1407b436c4d0405a5f01296c04a5701694c07a4f54493405a4b00a92407a4701e91405a4300a905ed23f0168edea2370168cc0395b0125680395901255c0495600e54c0395101251c049460125140793f65c4f80393b01e4dc0393301e4c80592f0164b80392b01e49c039230164880085f01e1780485b00215c0785301e1480084f0021340784b01a124008470021140784301a1040083f25c0ec008371740cc0082f0980ac0082701608c0081f01e06c0081700e04c04c5a01315801b5e012d6804b56006d4803b4e00ed3405a4901690405a3d00a8e405a3500a8c40495e00e5480394900e5040193d00e4e40193500e4c40392a0164980485e0121480083d01a0e40083501a0c404b4f012d2c04b47012d0c04a4f01292c04a4701290c05a3f0168ec05a370168cc0394f00e52c0394700e50c0393f00e4ec0393700e4cc0392f00e4ac0392700e48c0084f0021380484b01211c048430021080683f01a0ec0683701a0cc0582f0160ac0582701608c0381f00e06c0081700e04c04c5f01316c04c5701314c04b5f012d6c04b57012d4c05b4f016d2c05b47016d0c03a5f01297803a5d00e95c03a5500e94c03a5200e93c03a4b00e91c03a4300e8fc03a3b00e8e803a370168d803a3300e55c0495600e5540394f7a05380394b006528039470065180394300e5080393f00a4f80393b00e4e8039370164d80393300a4c80392f00e4b80392d00217c0485e01216c0085701214c0485200213c9504b00211c5b0430020fc0583b0020dc058330020bc0382b00209c0382300207c0081d00e06c0381a01a065e701800205c038160020540081400e04c03811006d3c01b4b006d1c01b4301293c04a4b01291c04a430068fc01a3b0068dc01a3301253c0394b01251c039430064fc0193b0064dc019330164bc0392b01649c0392300213c0484e01212c0084701210c048420020fc0183b0020dc018330020bc0582b00209c0582300207c0781b00205c0381301317804c5a01315804c52006d7803b5a00ed5801b52012d3804b4d01693405a4901691405a410168f402a390168d402a310125780495201e5340394901e5140394101e4f40193901e4d4019310164a80592601217804852002134940490021145a0410020f4068390020d40683100e0b1e2024012d3c03b4b012d1c04b4301293c04a4b01291c04a430168fc05a3b0168dc05a3301253c0494e00e52c0494700e50c0494201e4fc0393b01e4dc039330164bc0392b0164a8059270164980392300213c0484e01212c0084701210c048420020fde303b0020dde10330020bc0582b00209c0582300207c0781b00205c03813012d3c03b4b012d1c04b4301293c04a4b01291c04a430168fc05a3b0168dc05a3301253c0394b01251c039430164fc0393b0164dc0393301e4bc0392b01e49c0392300213c0484e01212c0084701210c048420020fc0583b0020dc058330020bc9302b00209c5902300207c0781b00205c03813 18 262143 7 127 11 2047 22 4194303
def cc_41_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d869c829c8084b05b53560a528752015102441a4381408640013f813f803692360129992980280328002800230a18951605158112860f860f01011c01000002 0x20934c8809100393800a4c21f0180020500283c0200d005b4f012d2c04b47016d0c02a4f00a92c02a4a00a91c04a4600a90c02a3f8208f802a3b00a8dc02a3300a8c80594f01252c0494701650e2713f8984ee231378784cc0292f00a4ac0792900a49c0292300a4840084f0161380484b00211c058430161080083f2680ec008371800cc0082f00a0ac0082700a08c0081f87406c0081787004c05c5f01316c04c5701714c02b5f00ad7402b5b00ad6802b57012d5802b5500ad3e0734e00ad2c02b4700ad0c02b4200a97c05a5e00a97402a4f8ac93802a4b00692802a4700691802a4300a90802a3f00a8f802a3d01657c0495b01255c059536b053c0794b61051c0794300a4fc0293b01e4e40293700a4cc0293100a4bc0292d00a4ac0292a00e4a62a12800a49c029268a04961b12400a48c0292100217c0585e01216c0085701614c0585200213c9804b00211c5e0430020fc0283b0020dc028330020bc0082d00a0ac0682900209c0082500a08c0282100207c1001b00205c0781385d1b004c6400b17004b4c00ad2002b44016d0002a388508d008860016da212360012d5002b4c8389b001a5c00a94000b54006d3002a4001717a1245d016d6617351006d3402b49006d1402b4101697405a5500693402a4900691402a4100a8e402a317bc53403949858514039410161780585200213406849002114068410028e21246c01719002c5c016d7004b4c8508d000b540028f005b5e848d7405b4e016d3402a4900a906112360168d54913d00e4e61013500e4c40585e0161480083d01a0e40083501a0c402a3c00b17802c5d006d3405b4a016d1801b4583897404a5a01295805a5500693404a4a01291801a4500691002a3e00a8f52814d0165140392900e4840585e0161480584901a10407a3800e4e00393001292804a4600a8f802a3d8284e60913101e4a40392101613805842012d6804b5600ad3802b4d01697802a5d00692801a468308d802a3500e4e40393100a4b40292a00a49a0b1258204900585e0161480682900a0852c35c00ed319f234814521461448004d20524c00e901242345145100293c0064d003b4c00a92001a445184f1ff13048c49002a387bcd7804b5a012d5a0235200ad3801b4a006d1802b420068f402a390068d402a317b8579db1526a45397c1425184f90e13d5a04a92a12639c178c30520020f4068390020d406831002074008158004f000814 16 65535 7 127 11 2047 22 4194303
def cc_41_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xcfc3e7e031e4366529f67cbe7a3554f2516e95324a19200c90064012c4b93854852e381510f648700369a10d507e10105e070202c1814040902010700800040000040000 0x716004c5000ed30079506c84f00793031418001b5e00ed6803b56006d4804b4e006d2803b49006d1804b4201ed0404b408f48f402a3955c8d402a3101e578079526d85380394901e508039416c84f80793d01e4a95512601e178078520020f4068390020d4068310020740081500717c01c5d01316c04c5a00715c04c5600715401b5f006d7801b5d012d3c04b4e012d3405a5f01296c04a5701694e1924f00692c05a4900691c05a430169064323f83c8f405a3b00a8e6422379008d405a3300a8c40795f01256c0495701e54dbb14f00652c0794900651c0794301e5063f13f6c44f40793b00e4e63e1378f04d40793300e4c40592f01e4ad5412701648c0085f3a01780485b0221640085702214cc9052022144c405000213c0184b00211c088430020fc0083d0220ec068390020dc008350220cc068310020bc0882b00209c0582300207c0881b00205c0781300b17c02c5e00b17405b5f012d6c04b57016d4c05b4f006d3405b4b016d2405b47006d1405b4383cd0402a5b01296802a5901295c04a5600a94c02a5101291c04a4601291405a3f8348f802a3b0168dc02a330168c80595f01256c0495701654c0594f5445340594b00e524059470165140594300e505b013f01e4ed8913701e4cc0292f0164ac0792901649c029230164840085f0161780485b00215c058530161480084f0021340584b016124008470021140584301a1040083f28c0ec008371a40cc0082f0160ac0082700a08c0081f04c06c0081701e04c04c5a01315801b5e012d6804b56006d4802b4e00ad3404a5e00a94802a4900a90401a3d00a8e401a3500a8c40794901e5040793d00e4e40793500e4c40292d01e4940485e0121480083d01a0e40083501a0c404b4f012d2c04b47012d0c02a4f00a92c02a4700a90c02a3f00a8ec02a3700a8cc0494f01252c0494701250c0793f01e4ec0793701e4cc0292f00a4ac0292700a48c0084f0021380484b01211c048430021080683f01a0ec0683701a0cc0282f00a0ac0082700a08c0681f01a06c0681701a04c04c5f01316c04c5701314c02b5f012d7802b5d00ad5c02b5500ad4c02b5200ad3c02b4b00ad1c02b4300a95c04a5600a95402a4f8e493802a4b00692802a4700691802a4300a90802a3f00a8f802a3d01257c0495b01255c0495301e53c0794b01e51c0794300a4fc0293d00a4ec0293701e4d40293300a4bc0292d00a4ac0392900a49c0792500a48c0292100217c0485e01216c0085701214c0485200213ca104b00211c670430020fc0283b0020dc028330020bc0082d00a0ac0282a01a0a63802800209c028260020940082400a08c0282100207c0781b00205c07813006d3c01b4b006d1c01b4301293c02a4b01291c02a430068fc01a3b0068dc01a3301253c0494b01251c049430064fc0193b0064dc0193300a4bc0592b01649c0292300213c0484e01212c0084701210c048420020fc0183b0020dc018330020bc0582b00209c0282300207c0781b00205c0781301317804c5a01315804c52006d7802b5a00ad5801b52012d3804b4d01297804a5201693402a4901691402a410168f401a390168d401a3101e5340794901e5140794101e4f40393901e4d4039310164b40792501217804852002134a0049002114660410020f4068390020d40683100a0f233034012d3c02b4b012d1c04b4301293c04a4e00a92c04a4700a90c04a420168fc02a3b0168dc02a3301253c0494b01251c0494301e4fc0793b01e4dc0793300a4bc0592d0164ac0592701e4940292300213c0484e01212c0084701210c048420020fe3403b0020de320330020bc0582b00209c0282300207c0781b00205c0781300ad3c04b4b012d1c04b4301e93c07a4b01e91c07a430128fc04a3b0128dc04a3301653c0294b01651c029430124fc0293b0124dc029330164bc0292b01649c0292300213c0784b00211c078430020fc0483e0120ec008370120cc048320020bc9f02b00209c6502300207c0581b00205c02813012d3c04b4b012d1c04b4301293c04a4e00a92c04a4700a90c04a420168fc02a3b0168dc02a3300e53c0294b00e51c0394300e4fc0393b00e4dc0393300a4bc0392d00e4ac0392700e4940292300213c0484e01212c0084701210c048420020fc9e03b0020dc640330020bc0582b00209c0282300207c0381b00205c03813012d3c04b4b012d1c04b4301293c02a4b01291c02a430168fc02a3b0168dc02a3301253c0494b01251c0494301e4fc0793b01e4dc0793300a4bc0592b01649c0292300213c0084e00a12c0484701210c0084201a0fc0683b01a0dc068330020bc0582b01609c0282301a07c0681b01a05c0681300b17c02c5e00b17404b5f012d7801b5d8d8d7004b5b012d6404b57006d5404b53012d4a353518c4d4004b4f012d2c04b47012d0c04a5f01297805a5d01293c04a4e00a92c02a4900a90c04a4200a90405a3f00a8ec05a3700a8cc0495f0125780795d8c05700495b00e5640495701255404953012548039518bc5400494f01252c0494701250c0793f01e4ec0793701e4cc0292f0164b40592b01649c0792500a48c0085f0121780085d0021700485b0121640085700215404853012148068518b81400084f0121380484b00211c048430121080083f2700ec008371880cc0082f0160ac0082700a08c0081f01e06c0081701e04c05c5e01714805b5e006d6801b56016d4802b4e00ad3402a4900a90401a3d00a8e401a3500a8c5af13d00e4e62c13500e4c40585e0161480084d0021140083d01a0e40083501a0c405b4f012d2c04b47016d0c02a4f00a92c02a4700a90c02a3f00a8ec02a3700a8cc0394f00e52c0394700e50c0393f00e4ec0393700e4cc0292f00a4ac0292700a48c0084f0161380484b00211c058430161080083f26c0ec008371840cc0082f00a0ac0082700a08c0081f00e06c0081700e04d8614400a4900682800209002b5a012d5a0b34e00ad0805a5e00e96803a56016949af24e00692801a468a490802a3e00a8e803a3900a8d802a3200a8c402a300165780495a012558059526b45380794a6145180794200a4f80293a00e4e40793800a4d80293200a4c40293000a4b80292d016178058520020b40682900209406821002074120190020540781100a8e1a1234828d300293c01e4d2221408844c004c588951418024c00a9022013000213224040888d0221030 17 131071 7 127 11 2047 22 4194303
def cc_41_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x51a026c43360092d0bf93ddf3adaaa58e9272a90d5871aa2dd6116b034ae170609c384e0006420006 0x5c5e00b16802c5601714801b4e006d3401b4c006d2401b4500ad0801b4101697805a5200693801a4d0068e801a390068d802a3194453403949570514039410164b55b1250161780585200213406849002114068410220a40582101f17803c5a00f15807c52006d3801b4d006d3001b49006d1403b42006d064f24d00a9255c24500a9040795e01e5480194e0065340193a0064e40193600e4c40792a5684980785e01e1480084d01a1240084501a1040881901e04401c5f93117801c5d006d6c04b5a006d6401b57006d5801b53006d4401b47006d1801b4501697c04a5b01295c05a5300693c01a4d00692c02a4900691e5024500690c01a410068fc01a3b0068e401a370068cc05a3101e57c0495b01255c0795300653c0194d00652c0394900651e4e14500650c019410064fc0193b0064e4019370064cc079310164bc0792b56449c0592300217ce905e01216c0085702214c0885200213c0084d00612c0684900211c0084500610c018410020fc0183b0020dc018330020bc0882b00209c0582300207c0881b00205c0781300717404c5a00715801c55006d7801b5d006d3804b4d00692405a410168f402a390168d402a310065240794101e4f40393901e4d40393101217804859012148088510221400083d01a0e40083501a0c401b4f012d2c01b47012d0c04a4f01292c04a4701290c05a3f0068ec01a370168cc0494f01252c0494701250c0793f0064ec0193701e4cc0592f0164ac0592701648c0084f0021380184b01211c048430021080683f0060ec0083701a0cc0582f0160ac0582701608c0681f01a06c0681701a04c01c5f01317801c5d00715c01c5501314c04c52006d5c01b56006d5404b4f930d3804b4d01297c04a5b01295c04a5301693c01a4b00691c05a430128fc04a3d0128ec02a390128dc05a350128cc02a3101257c0495b01255c0495301e53c0194b00651c079430124fc0493d0124ec039390124dc079350124cc039310164bc0592b01649c0592300217c0485e01216c0485900215c04853012148088513281400084f00612c0084702210c0083f0020f40483b0120e80683992c0e0008370120d8008350020d0048330120c40082f0160ac0082701608c0081f01e06c0081701e04c04b4f012d2c04b47012d0c01a4f00692c01a4700690c01a3f0068ec01a370068cc0594f01652c0594701650c0493f0124ec049370124cc0192f0064ac0192700648c0084f01612c0084701610c0083f0120f80483b0020dc048330120c80082f0060ac0082700608c0081f01e06c0081701e04c01b4f006d3801b4b006d1c01b43012d0802a4f00a92c02a4700a90c01a3f0068ec01a370068cc0494f01252c0494701250c0193f0064ec019370064cc0292f00a4ac0292700a48c0084f0121380484b00211c048430121080083f0060ec008370060cc0082f00a0ac0082700a08c0081f01e06c0081701e04c04b4f012d2c04b47012d0c01a4f00692c01a4700690c01a3f0068ec01a370068cc0594f01652c0594701650c0493f0124ec049370124cc0192f0064ac0192700648c0084f01e12c0084701e10c0083f0120f80483b0020dc048330120c80082f0060ac0082700608c0081f01606c0081701604c01b4f006d3801b4b006d1c01b43012d0804a4f01292c04a4701290c01a3f0068ec01a370068cc0394f00e52c0394700e50c0193f0064ec019370064cc0392f00e4ac0392700e48c0084f0121380484b00211c048430121080083f0060ec008370060cc0082f0160ac0082701608c0081f00e06c0081700e04c01b4f006d2c01b49006d1c01b43006d0404a4f01292c04a4701290c01a3f0068ec01a370068cc0494f01252c0494701250c0193f0064ec019370064cc0592f0164ac0592701648c0084f0021380484b01211c048430021080083f0060ec018370060cc0582f0160ac0582701608c0681f01a06c0681701a04c01c5f00717804c5d006d7c01b5e006d7401b4f006d3801b4b006d2401b43012d0801b4100697c01a5e0169764925c00696c01a5900695c01a5500694c01a5200a9464825001293c04a4b01291c04a430068fc01a3b0068dc01a3300657c0195e01e5764715c00656c0195900655c0195500654c0195200e5464615001253c0494b01251c049430064fc0193b0064dc019330164bc0592b01649c0592300217c0185e0021740085c00616c0185900215c0085500614c0185201a1464505000213c0484e01212c0084701210c048420020fc0183b0020dc018330020bc0582b00209c0582300207c0781b00205c0781385cdb005b5c00ad3005a48844910c806000716004c5000ad3005a508448f005a3031c18001b5e00ad6802b56006d4804b4e006d2802b49006d1804b42016d0404b4001697805a5285093802a4901690802a418448f805a3d9044f40393955c4d4039310164b556125016178058520020f4068390020d4068310020b4008256e4db007b5c00ed30079486c8510c6060 17 131071 7 127 11 2047 22 4194303
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_18 (Nat.sub p 576)) (cc_41_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_41_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_41_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_41_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_41_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_41_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_41_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_41_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_41_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_41_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_41_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_41_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0x25129b2724593d26c9c5140169f25b4e92c1c002d2e454b922a50914ae48a542450a000b478f11fc788de4127b1e2358f09fc784de3d47b1e135005a180293e3849d1c02800525c5cd722e6a31903b8cc1a4640ce2e6a11715c8b8a845c1400148f1613586d274364a2294850d9258709fc384ee248a1120408709bc42d02210610fa4487c0c4384ce1c0370e01386c9200290dfe8a6ff35f859a8c2c515fe6bd0a2347f9a9c20d761046d081357f9a941c975fe4bd0423682092c124e609263041247f9293fc4fe05498ff13b7f89bc04d49fe26b0013c7fd223fc4cc0147efd1287e892bf449001476fc1357d6293ed179f529a00a377c5273e2495f105000a337b9ae3dc4d1ea47ef5c507aca63d48dc0129ef394e79c0c00252ddd6b8eeb517841dbc4091e1066eeb507752e3ba941dd0a000947769223b4511bd69eeb5607592e3ac571bd68eea2356f4a737a4f1cd69ce6b427352739c8c1cd48cde93672c9a37c8fdbe476e3450718a638c101be46ee1b4070c18382d11c1050df2336f815b7c08dbd2680094364629b22d7db86a2dc245645af36c4d1916a6d935d6c91ab644d9916a4c8a5f6b52635a911ad248c8a5364527b2290da9268c8a3f69da63228ed9146ecf45e67a2933c979a1248cf2526791f33c8c99146ace24c669a233449191466cc25d644af3244d99224cc993964c98b24491912a40093f6349e31a4d98d2680093b62d1aafd1497e4bec2d606152e30c4c185248bf2535fdaf2fed497f4bcc01245fd292fc9340126ebe2445d1a7af48d174686ba14e5d9272ec9097426cba01800499ae48d96a69cb524e5b9a22dc9716a29eb5b5c5ad262d451c0125eb424457da7acc9715f68eb213657d272c29356148aaf94e57c9b0024ad5a6b0ad3545692a2b4551048beaab48555a22aa9115528882453411afaa4d25046bc8235353628a9a9754d49c82352411a7a8ad79456a4a2a365151aa8a4d94526a8234e50a2e284931046969fd604fc28208d1d3b8a09da4c4ec2027315139050823434ba2f26ad1135288974524b92f25c9492e49a9702a4bd2825c09904684953504ad202545110449e91a5e48d29246925234829193a48c9b208939206809015c41123a3a9391d47c82242465a82348c1194888214f4412f2209491049288241440a72205091027488136410a7218d710c6808625c410a3a0e939074848394e41c9f208509040768203300493a044d0f247e7923b3f6281fa530fd080792373e9a01f40c0f86887c0283c9199ec4f8f225c7a0243c8159e408ceb468769393b4989da4a4ed242761243aca700248cda49e6d24339c129b44bce507a6d12738c929b40bce127a6d02736d1f1bc510db4646d93e36c1f1b405c0109c6c01c004259ab180d5098662373489e9a4494cc06c66a3a33da019a8d8cd26c660260042194ad24a568662a3f3151b98a4fcc526e52b4130c9a94a8fcc146a5293f2fda4161144b06a25e24e2c1a8174d70b069c5b4502d92816c090b06845a2502c127164940b029c5803d294939584f4ad6a0561252941394c8e8a96805323629da814c4d8a502e008421adaf9440d06b6b64ec602753613a9809d0d835b572651c1328d09906835b531ad2f92c0906b4b648c60245b6122d80910d835a572352611a9108d04835a5322c1a0d68fc8904835a3b21a2810c1306b46e4134420d1a1040906b4663fa451fca28d6178766bc3b3521d92f0f4490764a43b13d1d8968ec4946b06c3625e1b1290d88e86c46c3615e1bc9a0d85486c274361361ac130020ec286be340340a1ad8c7180634d831a6018c36050d5c5f4702fa3417c1a050d4c284be2e0240a12d8af180576d82bb6015c3605095c5349829a4414c1205094c510681423f13c120508ec4c8a02604c0a11b8940f048688240240a11988c5704348a2225c10ca2850178386bc201240e1a90709683c6a01e1500e12b0704f4382521c1210a01b0529783526814a520a51d064d402946c1495a0b9a805c940292ac1493e0ad200548d029264140260041982e97c244881202405d2982e8ec1746e1014505c2f030978184a40c15e06c9a030548182740c13605c130020ac1504c00823011af8228d011068023530111f8088dc0d48a0205e015af00ad48054bc041240152900a4b40524a020360040d8040d8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 594 bds_41 (dagTraceF m_41 s_41 8 f_41) (cur_41 0) s_41 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_6 : treeBlockF 192 224 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_7 : treeBlockF 224 256 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_8 : treeBlockF 256 288 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_9 : treeBlockF 288 320 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_10 : treeBlockF 320 352 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_11 : treeBlockF 352 384 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_12 : treeBlockF 384 416 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_13 : treeBlockF 416 448 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_14 : treeBlockF 448 480 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_15 : treeBlockF 480 512 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_16 : treeBlockF 512 544 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_17 : treeBlockF 544 576 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_18 : treeBlockF 576 594 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nj_41_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_5 (fun _ h1 h2 => treeBlockF_at nb_41_6 h1 h2)
theorem nj_41_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_6 (fun _ h1 h2 => treeBlockF_at nb_41_7 h1 h2)
theorem nj_41_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_7 (fun _ h1 h2 => treeBlockF_at nb_41_8 h1 h2)
theorem nj_41_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_8 (fun _ h1 h2 => treeBlockF_at nb_41_9 h1 h2)
theorem nj_41_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_9 (fun _ h1 h2 => treeBlockF_at nb_41_10 h1 h2)
theorem nj_41_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_10 (fun _ h1 h2 => treeBlockF_at nb_41_11 h1 h2)
theorem nj_41_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_11 (fun _ h1 h2 => treeBlockF_at nb_41_12 h1 h2)
theorem nj_41_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_12 (fun _ h1 h2 => treeBlockF_at nb_41_13 h1 h2)
theorem nj_41_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_13 (fun _ h1 h2 => treeBlockF_at nb_41_14 h1 h2)
theorem nj_41_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_14 (fun _ h1 h2 => treeBlockF_at nb_41_15 h1 h2)
theorem nj_41_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_15 (fun _ h1 h2 => treeBlockF_at nb_41_16 h1 h2)
theorem nj_41_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_16 (fun _ h1 h2 => treeBlockF_at nb_41_17 h1 h2)
theorem nj_41_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_17 (fun _ h1 h2 => treeBlockF_at nb_41_18 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 594 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := nj_41_18
theorem lb_41 : LowerBin m_41 s_41 g_41 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0x3333333333333333
def s_42 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_42 : Nat := 0x1113131313333333
def ep_42 : Nat := 0x220202000000200000020000002000000200000000202020200000000000000000000001110101010000000
theorem epk_42 : ep_42 = edgePack 0x3333333333333333 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_42 : ∀ b ∈ bds_42, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_42 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 0 bds_42 (dagTraceF m_42 s_42 5 f_42) (cur_42 0) s_42 5 = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_42 g_42 ep_42 bds_42 0 (dagTraceF m_42 s_42 5 f_42) cur_42 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_42 : LowerBin m_42 s_42 g_42 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0xcccccccccccccccc
def s_43 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_43 : Nat := 0x4044c0004044c
def ep_43 : Nat := 0x448000004480004004800040048000404080004040800000000000000000004044000040440
theorem epk_43 : ep_43 = edgePack 0xcccccccccccccccc g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_28
theorem sub_43 : ∀ b ∈ bds_43, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x2 0xfef 2 3 2 3 5 31 6 63
def f_43 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 0 bds_43 (dagTraceF m_43 s_43 6 f_43) (cur_43 0) s_43 6 = true := by decide +kernel
theorem nc_43 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_43 g_43 ep_43 bds_43 0 (dagTraceF m_43 s_43 6 f_43) cur_43 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_43 : LowerBin m_43 s_43 g_43 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0xf0f0f0f0f0f0f0f
def s_44 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_44 : Nat := 0x107070f0307070f
def ep_44 : Nat := 0x200000000000608000004080006000800040008000000000000000001020200030202000104040000040400
theorem epk_44 : ep_44 = edgePack 0xf0f0f0f0f0f0f0f g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 7, g_32)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_32
theorem sub_44 : ∀ b ∈ bds_44, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_44 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 0 bds_44 (dagTraceF m_44 s_44 7 f_44) (cur_44 0) s_44 7 = true := by decide +kernel
theorem nc_44 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_44 g_44 ep_44 bds_44 0 (dagTraceF m_44 s_44 7 f_44) cur_44 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_44 : LowerBin m_44 s_44 g_44 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0xf0f0f0f0f0f0f0f0
def s_45 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_45 : Nat := 0x1010105010303070
def ep_45 : Nat := 0x20202000000040000020400000004000200040000000000000000010101000103030201010105010000040
theorem epk_45 : ep_45 = edgePack 0xf0f0f0f0f0f0f0f0 g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 6, g_31)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_31
theorem sub_45 : ∀ b ∈ bds_45, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_45 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 0 bds_45 (dagTraceF m_45 s_45 6 f_45) (cur_45 0) s_45 6 = true := by decide +kernel
theorem nc_45 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_45 g_45 ep_45 bds_45 0 (dagTraceF m_45 s_45 6 f_45) cur_45 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_45 : LowerBin m_45 s_45 g_45 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def m_46 : Nat := 0xff00ff00ff00ff
def s_46 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_46 : Nat := 0x17005f0037007f
def ep_46 : Nat := 0x200020000000480000004800000000000000000006000a0004000800120000003200200014005000040040
theorem epk_46 : ep_46 = edgePack 0xff00ff00ff00ff g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 5, g_24), (m_33, s_33, 5, g_33), (m_7, s_7, 4, g_7), (m_35, s_35, 5, g_35)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_33
  · exact lb_7
  · exact lb_35
theorem sub_46 : ∀ b ∈ bds_46, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x861410a080f057413a01c82e40700b11c0e0001 0x1c48188870a0612324082b81540e2c0c54546864915221a4466a859311220528224870a0612174f2e965d1cba1d24f9496e91c521963f2c7658dcb19854f0a96151c2a1853f0a7614e829b95360a6614bc29585270a46313c6259c4a188e31186218c3f187c30ec61b8c33286430bc6159c2a184e3098611841f0836105c209801f 13 8191 6 63 10 1023 15 32767
def f_46 : Nat → Nat × Nat := unpackForestF 0x64f192e15c191cb545910a443910924190c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 m_46 g_46 ep_46 11 bds_46 (dagTraceF m_46 s_46 6 f_46) (cur_46 0) s_46 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46 : treeBlockF 0 11 (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 11 (dagTraceF m_46 s_46 6 f_46) cur_46) = true := by decide +kernel
theorem nc_46 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 11 (dagTraceF m_46 s_46 6 f_46) cur_46) i = true := fun _ h1 h2 => treeBlockF_at nb_46 h1 h2
theorem lb_46 : LowerBin m_46 s_46 g_46 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def m_47 : Nat := 0xff00ff00ff00ff00
def s_47 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_47 : Nat := 0x1100170013003700
def ep_47 : Nat := 0x200200000000600000024000000000000000000000006000200040011001200130032001100140010000400
theorem epk_47 : ep_47 = edgePack 0xff00ff00ff00ff00 g_47 := by decide +kernel
def bds_47 : List (Nat × List Nat × Nat × Nat) := [(m_34, s_34, 6, g_34), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_23, s_23, 5, g_23), (m_17, s_17, 5, g_17), (m_0, s_0, 4, g_0), (m_36, s_36, 5, g_36), (m_9, s_9, 4, g_9)]
theorem kn_47 : KnownBin bds_47 := by
  intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_34
  · exact lb_18
  · exact lb_19
  · exact lb_23
  · exact lb_17
  · exact lb_0
  · exact lb_36
  · exact lb_9
theorem sub_47 : ∀ b ∈ bds_47, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_47 : ∀ b ∈ bds_47, canon b.1 g_47 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x25c0441e8800f471e80359e6b00ba717012d825a04b2096012b825604ac015021fe92b522da40360001 0xb8b24c5115af0ad7456aa4b520da506d1854ac2a552d2706928348c5a42151f128f45272c1311c96d04a4724a8121242d02158109c58420416820a4104a082115af12d48569a1b4a0da306d1494bc5a5a2d2b12948349c2a4d0d1f068f45272b1311c96c84a4724a41212c2d02158109c18420416820a4104a08212e2c9314474bc3a5d1d2a9294834941a461d1f288c872ac39552ca706528328c5942809f0a4e8526c81321c97124b490b40856042716108103a0819040a8204474bc4a521d2686928348c1a451d1f248c892bc595a2cab12548329c394d709f0a4e8526c41320c97064b4b0b40856042706108103a0819040a82044746839341d1a064d054682924151a06490d0300814342c021501078683024ae14550d030081461ad0ad58569cb342512d0e958749c92421d1e8a8e8546c2a35151a1257902b4715624a9185383294194620a10a4f8727a292e14969e16810ac084e3c21020e410620829041082074f0340819340c02058102a0814040886d3c96961b4725a18a93c94962a4725218a8fc34761a372d198e53c9296394724a18e4fc327619372c998e4bc525629273c918211c108c08452c1f960f8307618372c19960c8d05e282b14139a08cd03e381b1c0b9a04c369e1b4b0da386d0c549e5a4b15239290c347e1a3b0d1b868cc729e594b1ca39250c327e193b0c9b864cc725e292b14939e48c909e584b2c251611cb08c4843041f820f8107a682f14158a09cd046681f1c0d8e05cd0261b4f2da586d1c96862a4f99258a91c94862a3f0d1d868de2466394f78a58e51c9286393f0c9d864dda266392f14958a49c6246084f042588128108e08460421820fc107c083b041b820cc2064082f04158209c1046081f040d8205c1026001f 15 32767 6 63 11 2047 17 131071
def f_47 : Nat → Nat × Nat := unpackForestF 0x51290c9724a4319c13e0a96e4f8299935a26844968921115a22ac4538aaa11420a461128219001f 5 10
set_option maxHeartbeats 0 in
theorem rc_47 : dagCheckRootsV4 m_47 g_47 ep_47 21 bds_47 (dagTraceF m_47 s_47 7 f_47) (cur_47 0) s_47 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_47 : treeBlockF 0 21 (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 21 (dagTraceF m_47 s_47 7 f_47) cur_47) = true := by decide +kernel
theorem nc_47 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 21 (dagTraceF m_47 s_47 7 f_47) cur_47) i = true := fun _ h1 h2 => treeBlockF_at nb_47 h1 h2
theorem lb_47 : LowerBin m_47 s_47 g_47 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_47 kn_47 sub_47 gl_47 rc_47 nc_47

def m_48 : Nat := 0xffff0000ffff
def s_48 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_48 : Nat := 0x175f0000377f
def ep_48 : Nat := 0x2020000000000000000000000048000000480000060a0000040800001200000032200000145000000440
theorem epk_48 : ep_48 = edgePack 0xffff0000ffff g_48 := by decide +kernel
def bds_48 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 5, g_23), (m_37, s_37, 5, g_37), (m_10, s_10, 4, g_10), (m_39, s_39, 5, g_39)]
theorem kn_48 : KnownBin bds_48 := by
  intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_37
  · exact lb_10
  · exact lb_39
theorem sub_48 : ∀ b ∈ bds_48, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_48 : ∀ b ∈ bds_48, canon b.1 g_48 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x861410a080f057413a01c82e40700b11c0e0001 0x1c48188870a0612324082b81540e2c0c54546864915221a4466a859311220528224870a0612174f2e965d1cba1d24f9496e91c521963f2c7658dcb19854f0a96151c2a1853f0a7614e829b95360a6614bc29585270a46313c6259c4a188e31186218c3f187c30ec61b8c33286430bc6159c2a184e3098611841f0836105c209801f 13 8191 6 63 10 1023 15 32767
def f_48 : Nat → Nat × Nat := unpackForestF 0x64f192e15c191cb545910a443910924190c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_48 : dagCheckRootsV4 m_48 g_48 ep_48 11 bds_48 (dagTraceF m_48 s_48 6 f_48) (cur_48 0) s_48 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_48 : treeBlockF 0 11 (dagCheckNodeV4 m_48 g_48 ep_48 bds_48 11 (dagTraceF m_48 s_48 6 f_48) cur_48) = true := by decide +kernel
theorem nc_48 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_48 g_48 ep_48 bds_48 11 (dagTraceF m_48 s_48 6 f_48) cur_48) i = true := fun _ h1 h2 => treeBlockF_at nb_48 h1 h2
theorem lb_48 : LowerBin m_48 s_48 g_48 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_48 kn_48 sub_48 gl_48 rc_48 nc_48

def m_49 : Nat := 0xffff0000ffff0000
def s_49 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_49 : Nat := 0x1117000013370000
def ep_49 : Nat := 0x220000000000000000000000006000000240000000600000204000011120000133200001114000010040000
theorem epk_49 : ep_49 = edgePack 0xffff0000ffff0000 g_49 := by decide +kernel
def bds_49 : List (Nat × List Nat × Nat × Nat) := [(m_38, s_38, 6, g_38), (m_21, s_21, 5, g_21), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_20, s_20, 5, g_20), (m_1, s_1, 4, g_1), (m_40, s_40, 5, g_40), (m_12, s_12, 4, g_12)]
theorem kn_49 : KnownBin bds_49 := by
  intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_38
  · exact lb_21
  · exact lb_22
  · exact lb_24
  · exact lb_20
  · exact lb_1
  · exact lb_40
  · exact lb_12
theorem sub_49 : ∀ b ∈ bds_49, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_49 : ∀ b ∈ bds_49, canon b.1 g_49 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x25c0441e8800f471e80359e6b00ba717012d825a04b2096012b825604ac015021fe92b522da40360001 0xb8b24c5115af0ad7456aa4b520da506d1854ac2a552d2706928348c5a42151f128f45272c1311c96d04a4724a8121242d02158109c58420416820a4104a082115af12d48569a1b4a0da306d1494bc5a5a2d2b12948349c2a4d0d1f068f45272b1311c96c84a4724a41212c2d02158109c18420416820a4104a08212e2c9314474bc3a5d1d2a9294834941a461d1f288c872ac39552ca706528328c5942809f0a4e8526c81321c97124b490b40856042716108103a0819040a8204474bc4a521d2686928348c1a451d1f248c892bc595a2cab12548329c394d709f0a4e8526c41320c97064b4b0b40856042706108103a0819040a82044746839341d1a064d054682924151a06490d0300814342c021501078683024ae14550d030081461ad0ad58569cb342512d0e958749c92421d1e8a8e8546c2a35151a1257902b4715624a9185383294194620a10a4f8727a292e14969e16810ac084e3c21020e410620829041082074f0340819340c02058102a0814040886d3c96961b4725a18a93c94962a4725218a8fc34761a372d198e53c9296394724a18e4fc327619372c998e4bc525629273c918211c108c08452c1f960f8307618372c19960c8d05e282b14139a08cd03e381b1c0b9a04c369e1b4b0da386d0c549e5a4b15239290c347e1a3b0d1b868cc729e594b1ca39250c327e193b0c9b864cc725e292b14939e48c909e584b2c251611cb08c4843041f820f8107a682f14158a09cd046681f1c0d8e05cd0261b4f2da586d1c96862a4f99258a91c94862a3f0d1d868de2466394f78a58e51c9286393f0c9d864dda266392f14958a49c6246084f042588128108e08460421820fc107c083b041b820cc2064082f04158209c1046081f040d8205c1026001f 15 32767 6 63 11 2047 17 131071
def f_49 : Nat → Nat × Nat := unpackForestF 0x51290c9724a4319c13e0a96e4f8299935a26844968921115a22ac4538aaa11420a461128219001f 5 10
set_option maxHeartbeats 0 in
theorem rc_49 : dagCheckRootsV4 m_49 g_49 ep_49 21 bds_49 (dagTraceF m_49 s_49 7 f_49) (cur_49 0) s_49 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_49 : treeBlockF 0 21 (dagCheckNodeV4 m_49 g_49 ep_49 bds_49 21 (dagTraceF m_49 s_49 7 f_49) cur_49) = true := by decide +kernel
theorem nc_49 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_49 g_49 ep_49 bds_49 21 (dagTraceF m_49 s_49 7 f_49) cur_49) i = true := fun _ h1 h2 => treeBlockF_at nb_49 h1 h2
theorem lb_49 : LowerBin m_49 s_49 g_49 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_49 kn_49 sub_49 gl_49 rc_49 nc_49

def m_50 : Nat := 0xffffffff
def s_50 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_50 : Nat := 0x1337377f
def ep_50 : Nat := 0x24480000000000240048000000000204040800000000133232200000000010040440
theorem epk_50 : ep_50 = edgePack 0xffffffff g_50 := by decide +kernel
def bds_50 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28), (m_26, s_26, 6, g_26), (m_31, s_31, 6, g_31), (m_34, s_34, 6, g_34), (m_38, s_38, 6, g_38), (m_33, s_33, 5, g_33), (m_30, s_30, 5, g_30), (m_37, s_37, 5, g_37), (m_25, s_25, 5, g_25)]
theorem kn_50 : KnownBin bds_50 := by
  intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_26
  · exact lb_31
  · exact lb_34
  · exact lb_38
  · exact lb_33
  · exact lb_30
  · exact lb_37
  · exact lb_25
theorem sub_50 : ∀ b ∈ bds_50, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_50 : ∀ b ∈ bds_50, canon b.1 g_50 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xeccec5ce9ece9e80978e70ce7080698e42ce42803b8e14ce00a80001 0x1c5f2c5e1c5d0b5f0b5d0b5b0b590b570b550b530b510b4f0b4d0b4b0b470b450b431a5f1a5e1a5d1a4f1a4e1a4b2a491a431a421a411a400a3f0a3b0a3a0a370a360a33695f595d395b39596957595539533951194f194b19471943093f093b09370933292f292b29272923685f785d485b48596857685548534851184f184b18471843083f083b08370833282f282b28272823381f481b201738131c5f3c5e1c5d0b5f0b5d0b5b0b590b570b550b530b510b4f0b4d0b4b0b470b450b435a5f6a5d2a5b2a595a575a552a532a511a4f1a4b1a471a430a3f0a3b0a370a33195f195e195d194f194e194b39491943194219411940093f093b093a093709360933292f392b39272923585f785d485b48595857585548534851184f184b18471843083f083b08370833282f482b50272823381f381b381738130c5f0c5b0c570c531b5f1b5e5b5b8b5a5b575b561b531b520b4f0b4e0b4b0b4a0b470b460b430b421a5f2a5b2a571a530a4f0a4b0a4a0a470a460a432a3f3a3e2a3d195f395b39571953094f094b094a094709460943293f293e293d292f292e292b39292923292229212920185f485b80571853084f084b08470843583f783d483b48395837583548334831282f282b28272823381f381b381738135b6c7b685b6493608b581b506a6c2a60596c396029201850783c48301c5f4c5e1c5d0b5f0b5d0b5b0b590b570b550b530b510b4f0b4d0b4b0b470b450b437a5f6a5d2a5b2a597a576a552a532a511a4f1a4b1a471a430a3f0a3b0a370a33795f595d395b39597957595539533951194f194b19471943093f093b09370933292f392b81272923185f185e185d184f184e184b48491843184218411840083f083b083a083708360833282f482b48272823381f481b481738136b6c5b685b6463608b581b506a6c2a601950593c3930786c486028200c5f0c5b0c570c531b5f1b5e6b5b8b5a6b576b561b531b520b4f0b4e0b4b0b4a0b470b460b430b421a5f2a5b2a571a530a4f0a4b0a4a0a470a460a432a3f4a3e2a3d195f395b51571953094f094b09470943693f593d393b39396937593539333931292f292b29272923185f485b48571853084f084b084a084708460843283f283e283d282f282e282b48292823282228212820381f481b481738131b505a6c6a685a6432608a581a506a382a30596c3960786c486038100c5f0c5b0c570c531b5f2b5b23571b530b4f0b4b0b470b431a5f1a5e5a5b8a5a5a575a561a531a520a4f0a4e0a4b0a4a0a470a460a430a422a3f2a3e5a3b6a3a5a375a362a332a32195f395b39571953094f094b094a094709460943293f393b39372933392f492e392d185f485b48571853084f084b084a084708460843283f483b48372833382f382e382d381f381e381b481938133812381138100b4f0b4b0b470b431a4f2a4bc2471a430a3f0a3b0a370a33194f394bb1471943093f093b09370933292f392ba1272923184f484b70471843083f083b08370833282f482b40272823381f481b10173813001f 16 65535 7 127 11 2047 16 65535
def f_50 : Nat → Nat × Nat := unpackForestF 0x647151c5279d82127111db60555c4273980b57105c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_50 : dagCheckRootsV4 m_50 g_50 ep_50 13 bds_50 (dagTraceF m_50 s_50 8 f_50) (cur_50 0) s_50 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50 : treeBlockF 0 13 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 13 (dagTraceF m_50 s_50 8 f_50) cur_50) = true := by decide +kernel
theorem nc_50 : ∀ i, 0 ≤ i → i < 13 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 13 (dagTraceF m_50 s_50 8 f_50) cur_50) i = true := fun _ h1 h2 => treeBlockF_at nb_50 h1 h2
theorem lb_50 : LowerBin m_50 s_50 g_50 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_50 kn_50 sub_50 gl_50 rc_50 nc_50

def m_51 : Nat := 0x33cc33cc33cc33cc
def s_51 : List Nat := [0x1144114411441144, 0xcc00cc00cc00cc, 0x30c030c030c030c, 0x33cc000033cc, 0x33cc33cc]
def g_51 : Nat := 0x1104134c1304334c
def ep_51 : Nat := 0x200200000000248000020480000000000000000000402080204000800000000000000001104104010040040
theorem epk_51 : ep_51 = edgePack 0x33cc33cc33cc33cc g_51 := by decide +kernel
def bds_51 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_0, s_0, 4, g_0), (m_8, s_8, 4, g_8)]
theorem kn_51 : KnownBin bds_51 := by
  intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_0
  · exact lb_8
theorem sub_51 : ∀ b ∈ bds_51, 0x33cc33cc33cc33cc &&& b.1 = b.1 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_51 : ∀ b ∈ bds_51, canon b.1 g_51 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_51_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe207841e103801de0b588aab2a02a60a941a0167829e027419d02701951d9af6601980650588361057c25f017815d05740561cb6901b0001 0x14f0700a0e02c1d278360908d2e0f9341e0b80115006260d044018580109003a78074e01e9a0193c03258064700c86038fc071d80e3701c660153c02a70054d2c2980152c02a38054500a8601508029f8053b00a6e014cc02978052b00a4e0148c02278044b0088e0110c061f80c3b0186e030cca8179402b2504e3208c020f8041b0082e0104c071c0063401a78014d0029a00e4800c88264c05426004401228820050489a08134134880357044aa00d3c00a68010603c0a00f4f01e9603d1c07a18064f00c9c0192c03238064301c84018fc031d80e3a00c6e018d8031980d4f01a960351c06a18b93f16276284dc38998052f01a5a014ac02938052500a460113c02258044a0088e0311802218043f00876010dc0219804270084c01094020f8041b0082e0104c20180064c0a4800e0c0181a04230050880c480141a03944018b8081500c1e00434018580109007a780f4b01e8e03d0c03278064b01c940191c03230064300c7e018ec031b8063300a9e0152c02a38054300a7e014ec029b8053300a5e014b8029680c4f018960311c06218603f0b076120dc08198042f008560109c02118041f008360105c020980f4fa16973ad1c07a18064f01c960191c07218063f01c76018dc071980d4f9a2972a51c06a1c813f87276f04dcdc9980d2f00a560149c06918044f028965a12802238c04601886010fc0a1d8043702866010bc02158682a0084e0209802118041f028360105c0a098001f 14 16383 6 63 10 1023 19 524287
def cc_51_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0a3808e023418d023018619865610184060057435c057005b056c0541cae913604c0120448011044010f042c40a0414505001400308003 0x78111d02c784d1d1347c911e85c76151c83c010d0141ca69362a4aec91ba245da9100d5ed65740d5cd056b3156c8556b1540354aa94ea65340d3e9e4f40d3c014e80536944d40534034ca492e8a4b5705a32158703a040d8041d7e068141905061c016010540414050440534644c1a04c051018944624d19244035718154034f0053405061781403d3c0f4b03d1c0f430193c0e4b0191c0e43018fc0e3b018dc0e330353c0d4b0351c0d436c4fda93b664dd7133034bc052b0149c0d230111c044601114143f050ec1437050cc0c2f010ac042a0109c04260308c141f0506c14170504c063f018ec0637018cc0d3f034ec0d37034cc052f014ac05270148c0c3f030ec0c37030cc042f010ac04270108d581f5206d30174604d595c5297110304004007584ed41315c3e0810814404900c4c3a110043c480d0e03442091124040530d834 14 16383 6 63 10 1023 18 262143
def cc_51_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5b10c06f1bc2f0b4ab28a620845e3709c06c5565054050131358d0304c02c4831c4701c06118006 0x2e83ab00db002ebe088901a0a05ae934b2052d130b20f2d94cb0092a13d8c4eb1936c44d6f134b812ab846220a820268e4d24244a85500544a2511d014a24d29244035728154014d20018720526144984d272449a5725954034f014180105239448e4d242448c550052484512113488912195c82552013c054d00414 10 1023 4 15 10 1023 18 262143
def cc_51_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01e60b2058c1c01de09ec2f407613b01c84e407203901b84d42680a3451027063609a04a0c4821a289100900400200100002000 0x1b50802507f24400a4c4823c0094c4812c7001002b4c7b1346f0206e1300084c01c5e8645a8545601c528435a823567c34e4934d00a4d01a4900a4501a418115a7e1567d14e5514d7d13e7c13976132741316d1303305a250567a04e0084d0084c02849008457904202841028401402a09026631547714c621547514c610347102c70124600445f1446c14d6a14a67146651455e1447313e7213d5212d4e1253204a1f0466f03e6e0321302a070264401a3e016471446c244691540193c4d134430183d01447144471346a244691540193c009340281800814310381b034671340285800854300481a0445112c4c124420183c014652440195c5414c5013c4b1344612c410183b01461014 13 8191 6 63 11 2047 20 1048575
def cc_51_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb53cbfa58328278e3c01c4ede26e0a8793c29e04f02780d746813401984c82640320178ca0e1da0c104101c20c10318104042001 0x8324469154019440193c009340281800814a045e01c5d01b5e01b5d01b4ea034901b4201b4100a5d01a5900a5501a5101a3901a319f15d8b159851559e1510194d971459313d821350085d0285900855028510184a018460182a01826019380084c0284001a5e01a5d9625501a528f24a8124601a3e01a3201956961559c14e8b14a9b146681420193e0093a00936019320192e0192d0185a018560183a018360081d0281900815028116935401a3800a3480144019340283800834694507f1340095c9645e01c5d9935d92359853559835101b4d9734500a5d01a5900a5501a510195e0195d0194e9614901942019418e13a7e1360192e019220085d0285900855028510184a018460182a0182601b449445a9345601b5e9235a9135601b528834e5334d00a3d01a3900a3501a318d14a8c1497d146531417d136891353605a2a0560083d0283900835028311702a0c026019247713475144481300084c02840482440195c691540193c0093402818008148f25a8e2568d24e8c24d7c245452420195e8b15a8a15601952891467c1450193e0093a00936019328812e4512d3505a280561603a0b0360081d0281900815028110083c0283000a5c01a500085c028506a1304714401b50831507f1446a1304724447340 13 8191 5 31 11 2047 20 1048575
def cc_51_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x3e1e883c00400 0x194c0083c0283001c5e01c5da045501c5201b56a035501b4e01b4d01a4901a4100a3d01a3900a3501a319414d841459213da3139a2135681310185a018560083d0283900835028310182a0182600b5c 10 1023 5 31 11 2047 20 1048575
def cur_51 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_51_5 (Nat.sub p 160)) (cc_51_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_51_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_51_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_51_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_51_0 p) (Nat.blt p 32)
def f_51 : Nat → Nat × Nat := unpackForestF 0xa2273444d405a5cf3499e2bb3c54405a3cd94e9b28c0252e59aecb3519668b2c52404a3c8c5a918ad22d6a45ab0093f884b51095a21274424d882b51055a20a34412e01276f3169e62b3cb5a832a0f2d59e4ad3fa507f488f2559e49f3c9397b268f2139e421009377729870919d4a61c2456e27cdc4f5c416381246e07cdc0c8e12236244382bad2911a4aa1c15a672687055995221c1555726cae4d5840a2f82e5f044ae4d1749a2b84a58298b24c1641e2c0245708c70550e0a72a1543829aa0911449a281543827a969112cae261344b2a8704d4e09723244472688c550e096a0244402b8844d100aa2013c3803472910e42e1e134390a8744d0e41e1c016012665c4fcb89d9a04c2e26e5e910c49a179542f0285c4cc04250c94c2b2b8320bca52e0c82b266a04c5706413920341a4b84090084121014c1a268341706c9e0e02c1b048341106411808460e27e1c4ec5426071370f488244d03caa081340f0281c4cc04150103f0207614900081b84230032880c480141a0185403078040cc04130001f 8 11
set_option maxHeartbeats 0 in
theorem rc_51 : dagCheckRootsV4 m_51 g_51 ep_51 164 bds_51 (dagTraceF m_51 s_51 7 f_51) (cur_51 0) s_51 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_0 : treeBlockF 0 32 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_1 : treeBlockF 32 64 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_2 : treeBlockF 64 96 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_3 : treeBlockF 96 128 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_4 : treeBlockF 128 160 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_5 : treeBlockF 160 164 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) = true := by decide +kernel
theorem nj_51_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_51_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_51_1 h1 h2)
theorem nj_51_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_1 (fun _ h1 h2 => treeBlockF_at nb_51_2 h1 h2)
theorem nj_51_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_2 (fun _ h1 h2 => treeBlockF_at nb_51_3 h1 h2)
theorem nj_51_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_3 (fun _ h1 h2 => treeBlockF_at nb_51_4 h1 h2)
theorem nj_51_5 : ∀ i, 0 ≤ i → i < 164 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := block_join nj_51_4 (fun _ h1 h2 => treeBlockF_at nb_51_5 h1 h2)
theorem nc_51 : ∀ i, 0 ≤ i → i < 164 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 164 (dagTraceF m_51 s_51 7 f_51) cur_51) i = true := nj_51_5
theorem lb_51 : LowerBin m_51 s_51 g_51 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_51 kn_51 sub_51 gl_51 rc_51 nc_51

def m_52 : Nat := 0x3333cccc3333cccc
def s_52 : List Nat := [0x1111444411114444, 0xcccc0000cccc, 0x3030c0c03030c0c, 0x3300cc003300cc, 0x3333cccc]
def g_52 : Nat := 0x1113044c1333044c
def ep_52 : Nat := 0x220000000000000000000000002004800200048000204080200040800000000000000001110044010000440
theorem epk_52 : ep_52 = edgePack 0x3333cccc3333cccc g_52 := by decide +kernel
def bds_52 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_1, s_1, 4, g_1), (m_11, s_11, 4, g_11)]
theorem kn_52 : KnownBin bds_52 := by
  intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_1
  · exact lb_11
theorem sub_52 : ∀ b ∈ bds_52, 0x3333cccc3333cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_52 : ∀ b ∈ bds_52, canon b.1 g_52 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_52_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf503d01f403cc1ee17598aab2a02a60a941a0167829e027419d02701951d9af6601980650588361057c25f017815d05740561cb6901b0001 0xf0141c0283e49006260e84400878360d0031f8063b00c6e018cc069f80d3b01a6e034cc02978052b00a4e0148c061f80c3b0186e030cc02178042b0084e0108c880f9081b2002e3404c03a78074e01e9a0193c03258064700c86038fc071d80e3701c660153c02a58054700a86034fc069d80d3701a66584bcac9594927232460113c02270044d190980112c0223804450088601108021f8043b0086e010cc02178042b0084e0108c020f8041b0082e0104c069c0053401a5001490021a09a3001a90015105426004401248820090491a082341368803970452a00d2800a48010a03c1200f4f01e9603d1c07a180e4f01c960391c07218ba3f16476288dc39198054f00a9c0152c02a38054301a84014fc029d80d3a00a6e014d802998052f00a56034a802938052600a460113c02258044a0088e0311802218043f00876010dc02198042f008560109c0211804170082c01054211803a3000a9814500191a02a44082600c480151a03b4401cb8089500c9400524018500109007a780f4b01e8e03d0c072780e4b01c8e0390c311f85a3b0946e048cc02a78054b01a940151c02a30054300a7e014ec029b8053300a5e014ac0293805230089e0112c0223804430087e010ec021b804330085e010ac0213804230083e01078020e80f4fa16973ad1c07a180e4f9a4972a91c0721c823f87476f08dcdd198054f01a960151c06a18053f01a76014dc06998052f01a560149c06918044f028965a12802238c04601886010fc0a1d8043702866010bc0a1580427028460107c020d8681a0082e0205802098001f 14 16383 6 63 10 1023 19 524287
def cc_52_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf817c03e01ec1f607a07a0d3e59e04f027032c3940ca0248324084399a4c025c12c092109003c31c08d045840c80600300102002 0x78511d018788d1d2347cd11e95c76550152c720600414a6d36734aecd1ba345dad100e5ed69740e5cd096b3256c8956b2540394aaa4ea6936923e9c8f4052d944a80d29034a2292601494052403485705a46158042d7e0a81429050a1c02601094042405084701a040580434648c1a04c051018a44628d19344039718254034a00524050a1782403d3c0f4b03d1c0f430393c0e4b0391c0e436c8fdaa3b668dd72330153c0d4b0151c0d43014fc0d3b014dc0d33014bc0d2b0149c0d230111c044601114143f050ec1437050cc142f050ac14270508c0c1f0106c041a0105c04160304d105c42171413001d6153504e481005c5090129343e130043c3c0b129243a0f13a344c5700554035312144341700c1801050f8103c0d0e024 13 8191 6 63 10 1023 18 262143
def cc_52_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5b10c0700b8ae0b46b28a620845e3781d1741c164d725c161418f13c0f0384861c4701c06118006 0x2e83ab40db002ebe088901a0a05aea34b64c2c83cb2052d124b0132a23d9e8eb1a36c48d6f234b812ab846220682016a08d28b44a89500644a09128234a2d127a54018d262447409262349ad100e5c969500524800a1c8248e5123a3492d12415c8c5500d2c05060041484912123488d121a5c829520128054900424 10 1023 4 15 10 1023 18 262143
def cc_52_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01e60b2058c1c01de09ec2f407613b01c84e407203901b84d42680a3451027063609a04a0c4821a289100900400200100002000 0x1b50802507f24400a4c5123c00a4c5123c7001002b4c6f1207b0346e2300084c01c5e8645a8545601c528435a823567c34e5234d8125a7e2567d24e5524d7d23e7c23976232742316d2300094d0194900945019413305a290567a04e0084d0084c02849008457904202841028401401a09016632547724c622547524c610347102c60144700245f2446c24d6a24a67246652455e2447323e7223d4d12a491263204a270466f03e6e0324402a3e0261301a07016502446c344692540192848124430283d02450244502346a3446925401928009240282800824310382503467234028580085430048240444c12847124420283c0246534401a5c5424c4f23c4b12846124410283b02461014 13 8191 6 63 11 2047 20 1048575
def cc_52_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb53cbfa58328278e3c01c4ede26e0a8793c29e04f02780d746813401984c82640320178ca0e1da0c104101c20c10318104042001 0x833446925401a4401928009240282800824a045e01c5d01b5e01b5d01b4ea034901b4201b419f25d8b259852559e25101a4d972459323d822350095d01959009550195101939019310085d0285900855028510184a018460181a0181601a380084c0284001b5e01b5d9635501b528f34a8134601a56962559c24e8b24a9b2466824201a3e01a3d01939019310092d0192900925019210185a018560082d0282900825028210181a01816693548024401a3401938009340283800834694507f23400a5c9645e01c5d9935d92359853559835101b4d9734501a5e01a5d01a4e9624901a4201a418e23a7e2360095d01959009550195101929019210085d0285900855028510184a018460181a0181601b449445a9345601b5e9235a9135601b528834e5334d8d24a8c2497d246532417d236892350093d0193900935019313605a2c0560083d0283900835028311701a0c01601a347723475244512300084c028405134401a5c69254019280092402828008248f35a8e3568d34e8c34d7c3454e34201a5e8b25a8a25601a52892467c2458823e4e23d0092d0192900925019213505a2b0560082d0282900825028211601a0b0160083c028300095c019500085c028506a2305024401b50832507f2446a2305024450340 13 8191 5 31 11 2047 20 1048575
def cc_52_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x3e1e883c00400 0x1a4c0083c0283001c5e01c5da045501c5201b56a035501b4e01b4d9424d842459223da3239a22356823101949019410093d0193900935019310185a018560083d0283900835028310181a0181600b5c 10 1023 5 31 11 2047 20 1048575
def cur_52 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_52_5 (Nat.sub p 160)) (cc_52_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_52_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_52_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_52_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_52_0 p) (Nat.blt p 32)
def f_52 : Nat → Nat × Nat := unpackForestF 0xa2473448d405a5cf3499e4bb3c94405a3cda4e9b48c0292e59aecb3519668b2c9240523c8c5a918ad22d6a45ab00a3f886b510d5a21a74434d884b51095a21234423e01476f3169e62b3cb5a834a0f2d59e52d3fa507f488f2959e51f3ca397b068f2139e42100a377749870d19d5261c3456e47cdc8f5c416380246e07cdc0c8e1a236344384bad2d11a52a1c25a674687095995a21c2555746cae8d5840a2f82e5f044ae8d1751a2b84a5b260b0491640a2c04c5708c70950e1272a2543849a708f93da2282344f4a8708f52da2262344b4a8704a919a22315c474688c550e09320344404b8848d1012a201283805472d10e4ae1e234392a8748d0e40c1c026014665c8fcb91d9a04c2e46e5ed10c51a17a542f0485c8cc04250c92f1925654d406493942402446848570949212144192463407c680d8d0171b2483c0506c220e0141b0683404c6426008460e47e1c8ec5426072370f688248d03d2a082340f0481c8cc040d0123f0247614500091b84130036880c480151a01a5403250048cc040b0001f 8 11
set_option maxHeartbeats 0 in
theorem rc_52 : dagCheckRootsV4 m_52 g_52 ep_52 164 bds_52 (dagTraceF m_52 s_52 7 f_52) (cur_52 0) s_52 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_0 : treeBlockF 0 32 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_1 : treeBlockF 32 64 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_2 : treeBlockF 64 96 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_3 : treeBlockF 96 128 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_4 : treeBlockF 128 160 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_5 : treeBlockF 160 164 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) = true := by decide +kernel
theorem nj_52_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_52_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_52_1 h1 h2)
theorem nj_52_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) i = true := block_join nj_52_1 (fun _ h1 h2 => treeBlockF_at nb_52_2 h1 h2)
theorem nj_52_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) i = true := block_join nj_52_2 (fun _ h1 h2 => treeBlockF_at nb_52_3 h1 h2)
theorem nj_52_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) i = true := block_join nj_52_3 (fun _ h1 h2 => treeBlockF_at nb_52_4 h1 h2)
theorem nj_52_5 : ∀ i, 0 ≤ i → i < 164 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) i = true := block_join nj_52_4 (fun _ h1 h2 => treeBlockF_at nb_52_5 h1 h2)
theorem nc_52 : ∀ i, 0 ≤ i → i < 164 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 164 (dagTraceF m_52 s_52 7 f_52) cur_52) i = true := nj_52_5
theorem lb_52 : LowerBin m_52 s_52 g_52 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_52 kn_52 sub_52 gl_52 rc_52 nc_52

def m_53 : Nat := 0xcccccccc33333333
def s_53 : List Nat := [0x4444444411111111, 0x33333333, 0xc0c0c0c03030303, 0xcc00cc00330033, 0xcccc00003333]
def g_53 : Nat := 0x4044c13333333
def ep_53 : Nat := 0x448000020000004004800200000000404080200000000000000000000000004044010000000
theorem epk_53 : ep_53 = edgePack 0xcccccccc33333333 g_53 := by decide +kernel
def bds_53 : List (Nat × List Nat × Nat × Nat) := [(m_29, s_29, 7, g_29), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_11, s_11, 4, g_11), (m_3, s_3, 4, g_3)]
theorem kn_53 : KnownBin bds_53 := by
  intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_29
  · exact lb_6
  · exact lb_8
  · exact lb_11
  · exact lb_3
theorem sub_53 : ∀ b ∈ bds_53, 0xcccccccc33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_53 : ∀ b ∈ bds_53, canon b.1 g_53 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_53_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1074e2a9c05203a4013c1a7804f009e013c027804c0698013002541ca809501240e48049008f071e023c047808f011e022434480732c53280540001 0x848d00714c07c5102d3440409702a2540a05b02416408c5302213c0064b00081807805004954002060090140605701114c0384f00b12c002060080140605701714c0584f01512c002060140140445500094401c0500e1540024d00601402c550009240140500905c0201500704c0180f00502c0020701c15e06c5741a15c012568049560645540495404c5481214e0405340f13e0344f40c12e0284b40081d002068008190020600401600205403014002044a545f28116c9c45725d14c02b5f258d6c02b57254d4c02b4f250d2c02b4724cd0c03a5f24896c03a5724494c03a4f24092c03a4723c90c03a3f00e8f402a3b00a8e802a3700a8d803a352008d07e15f1d85786e15b0125686c1570125585a1531145484314f0e45383114b0065282f1470065181d1430085080393f00e4f80393d00a4bc0292e00a4b40085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020740081b0020640081700205400813002047be34fee0d2fb3347df0d0f7124fdac92f66247ca490f1e23fc488ef0d237acc8ce8f14f9d852e5b1477c850dce13f6bc4ed941374384ccea12f3144acaa12700448c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c0001f 15 32767 7 127 11 2047 22 4194303
def cc_53_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a19a09629609225fa5e05c15a15434e34e04643a63813043002462022001841801611411401210c3082042021020001 0x1fa2a01b44014880691004a24245a828ad00d7825ad04b567c6a4c8d3881a6bd24978482068f41d1c81a3507462ec525d0a08193d05272064d414988084d0108a020f4041c8083501062e04f158a202a3403288024d0151a01944012486057024aa0081866028dcd11b12e01a546a298d04f190962c13060468485700ca42a14058488a457138aa2e13c010308405130a220014584689455158a61f01452468984d13092272342229894510151a009340546802491009a20124 12 4095 5 31 11 2047 19 524287
def cc_53_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8618608417e36aa6a06436405e35e05e05265205204c34c04c04634604604604604603a63a00f60e0064041021001000 0xba512e924bc8d2615cb85535344b09b33a64ca5730954c0532f93c094b00418b60500554a8512601403510041896052a15c2e532893c9c4b00418940528944014d248149c510052490052605c961325044920f2402c01072c95eb0576b94eac536a94c035280d46a65140d442650a913ea04f6792e9a4b4041d0106804190106238160105630140104622346c560815003510bb447ed00bb48 12 4095 5 31 10 1023 18 262143
def cc_53_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c49a19819619609229208e25ba5a05815615034a34a04243663412c42c02061c21c01441401211011000e1083042002 0x3f91a73168b02c012550c22a3f340306b80ad50052a03a54012a9bd17ac22efd35df86aa06d37d9a481b457c683e8967c92882a4d074920a9141d20f8159ee2a20e53414a4839450528202174042a8084d01092021140420f513cd02a80a8d024aa00934054681255004921714c0328802063800a74344e64d81299390a67113cde259a4503691a5916c092b19c543492a6614cc8289ac4f0040c5e014c626974053491a6815cc428970053311a63144c6249908d2a0ae6215405468024d0151a00924 12 4095 5 31 11 2047 19 524287
def cc_53_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0066c5912a3838d063018a0a1067b25c4a682578a55252ca4224e0a3800d823600d023400d003304c032f04bc02f00b812b0ca4200a4000 0x89124882340495401944008189e0149b450872349f16c01968019649d1607c15c049544114c01944862343f14c99144852348412499454831249b564822343e14c9a148981441314002a447123803a347a16c049640393c6f138039340493002c6402a445f23803a347916c049640393c04938039346f13002a443423803a343d15c019540193c32138039340193002c5402a442223803a343c15c019540393c01938019343213003b447224c02a447816c049640292c6f128029240492003b6403b446024c02a447716c049640292c04928029246f12003b443524c02a443b15c019540192c32128029240192003b5403b442324c02a443a15c019540292c0192801924321208e24802a448c23802a3489014863408a15c88150841348434486454851388313400926009258d34f8b34b873478234302a4f02a4b02a4702a4302a3f02a3b02a3702a337f14f7414b6d1476a1434413f3713b301372d1330292f0292e8112d0084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008170081500813 14 16383 6 63 11 2047 20 1048575
def cc_53_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xce03803af41de80bc037606e80d80aaf035c06b40c99a92032206400c7818f011c06242b79a219c3e087410e011c00222c3c106820c0218000458001 0x88120bc45002b6c01b6801b64c036004b58b535001b48b134002a6cbf2600396cbe16087120bb348af34086120bb4548512085120bc56402b4cba34802b44ac340b924802a44b8148039448212002a54af24002b5cb645db545502b5d02b5502a5e02a5db424e01a4a01a46ac24202a3e02a3a02a3602a320395d039550392d03929039250392100859008510082d00829008250082102a44af24002b48ae024ae344af45402a340392400828ad024b245ab145602b4d02b45b025e04a5a04a56ac25202a4e02a4d01a3e02a3a02a3601a320394d039450392d01929039250192100849008410082d008290082500821c345fc145bbd457b745302b5f02b5e02b5b04b5a02b5702b5602b53b335202b4f02b4e02b4b01b4a02b4701b4602b43ab34202a5f02a5b02a5702a5302a4f02a4b02a4702a4302a3f02a3e02a3d0395f0395b03957039530394f0394b03947039430293f0293e0393d0292f0292e0292b02929029230292203921801200085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082d0082b0082700825008230081f0081d0081b00817008150081303a340193402a34019241815ca935802b54a825803a548d2347d16c049640195ca7158a61540195003a340393402a34029241714ca434802b44a324803a448b2344215c019540494ca2148a1144049408a124 15 32767 7 127 11 2047 20 1048575
def cc_53_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd03ba03485e900ca119403044e080b9117202c04d800ae055c02b805583913522023c147808e031c022c1b89a5c2a232c40084870802021c0400001 0x15124df564de24803a44d216c04964cc15c01954ca14c02948dd14402940d026c04a64db14c029440292c049284f1240292003b64cf26c04a64d914c029440292c6f1280492402920c925c01a54d714c029440292c019280c1240192003b54c825c01a54d514c029440192c32128019240292001c5401b5403a54009540293402c5e02c5dd3359d235101b4dd134901b45ca34102a5d02a5502a4d02a4902a4502a41d0159cf1510394d4f149039456f1410085d008550084d00849008450084104c5402b441513801a440094402934cd45ecc452cb35e04b5a04b56ca35202b4e02b4d02a4d02a4502a3d01a3902a3501a31c9149c81410193d0c13901935321310084d008450083d00839008350083103a3d00a3a02a3602a3502a345915e0495a049566f1521214e0194a01946321420293e0393d0092e0092d0081d008190081500811e745fe445be1457dc45302b5f02b5b02b5702b5302b4f02b4b02b4702b4303a5fda25b03a57d825303a4fd624b03a47d424302a3f02a3e03a3d02a3702a3502a3302a320295fce15e0295b0295a029570495602953029520294fc714e0294b0194a029470194602943029420293702936029350292fc612e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b0082700825008230081f0081d0081b00819008170081500813008118e13004b68b636001b5cc435802b5401b508d1208c13001b58b235002b4cc234802b4404b408b12088120 15 32767 7 127 11 2047 20 1048575
def cc_53_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf117e02d84db00ae115c02944d280a30546028c0500386350c02101420083030602001b31a1b9636006c00988130026002c405010902041c0800002 0x3d0db0096c803a3c0251c1488d007460ff12801c9200b191e66d804b6401d1e1bc8e00946803a307e89400e491da6b801b5401d1e0068e01e46801a307d89400e490058a8ec35c00daa0068f06447001a3401d183e44a00724801c5400daa00ad50014a80392401e2f00f175ee6b2f635100da6bd4d240368aee3417a12cbcc9440549a52249015229bc904072ba03955014a680e5240528a039410042e8021540109a0084900422802104098a803b440b11c006d10014880392478a2f3c1149de6bc04b5a025ab3b8d480769c03b4d76924bb09040347a0f23900d1a8c88c40729a039450149e8064e40526a01931004268021140107a008390041a8020c6168bf0845b82a2bc0114c056befe35b015abbf0d4c0569efa34b015a3be0d0c074bef225e01d2d80e968074ae04a5601d2980e9480749eeb24e01d258069280748e01a4601d2180e9080747ec623e01d1e80e57c072b60395701ca980e53c072960394701ca180a4ec05274039390149b80a4d807266039310149380a4980524a0085f0042d80215c010a60084f0042580211c010860083f0041e8020ec0106e00835004198020bc0105a0082b0041480209c0104a008230041080207c010360081700409ba4d60056a80195c014ac3a0550032a0cd14c00ca2398d2005688d316c024b201253005290e5144014a0006491c0680df45001d3638c981c42d80196800cb200a581c02b801954 15 32767 7 127 11 2047 21 2097151
def cc_53_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0d180a300440488010e06180c3008503040e0013f817f00fc05ec1b88a27944e009c00f881f003e005c40b0115021c1c38006020b0216000058000 0x8e91a468572302a91f14c0040c44c0522e289120148e92245855238279110148d12245c4922e269182440709e4584d00348800924890924484d2264880613c8889a478d501a4991b2448c8b6454590742b91413c014960020622002801c5fc9a2d80715f248a78d35fc41ade10d5efe6a77e34f00da5806d1efa68603a5fbe12d80e95ef64a603a4f01d2680692c0349401a4700d2300e916d848803a3f6a11d80e8dd1e4676a15fb10af56856c092b558157024ab51854e622a40394f01ca700e5365e27f2713e9109d80a4ea4026e02936878998084c80325e0192e00c9680217c010b6008570042980213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103a0081b0040c80205c0102a0081300408806970074b10d25400d283c4930034890c15801caa3dc9b0094c804a4c01d24428910074810914801ca20068d20868103450015b641cd820c4d801a6800d3200e982084b801a540b11a40d5920469002b447b136012991e04b801a547712600e9220248803a40 15 32767 7 127 11 2047 21 2097151
def cc_53_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20b20a66a60a60a03a00a00a00a00a009469406966806045e15c15c058256156054121a2001e11c11630a6081004000 0x9f15c9e94c0b13c9d12c004189a8149d134005249a0149c05c9b84c9b03c9a8349a02c0041ca295ea215da194ea114da093ea013d9f93c0153a015369e13501534099329d92e9c92d0041d0041a004190041899816004159901400411982549214806940015340b23494a4000f44006340b24894b549735a96b569634e95b429525e0265a026569425201e4e00e4a00e4601e421923e06a3d6a939119310152d00d290152500d210043d004350042d0042900425004219314c8e13400e44015340052492b549224c016446415c9193c1912c8e92090a540794c015388d930 12 4095 5 31 10 1023 20 1048575
def cc_53_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x806f4de839466cc85722e050c98930224404800f89e13c0744d19822e25c0b0933134240318600660c001800 0xe44025540054400e4402554005240b13c0153400418ae014b0354afa6c02664af15cae93cad92caa940aca44a296c02558a9950aaa54ab94ca893ca793400418a5014a7124a4814aaa44aa15ca6934a401400e4400544a8a44a7144a7134a7a449f15ca695400e4400524a4944a4934a52449c15ca4154ab354a226ca9a64a915ca814ca6144a593c0252c00418a3814005549f1349c014005449e9349b81401534004189b014 11 2047 4 15 10 1023 20 1048575
def cc_53_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf84f22b4937cabe05d0ae816c2b605b02d035c3ac0d602b01541a41d0093d29c046223010848013e09e04f0070204d0200082001 0x1a549192400e910052983214801ca200a502582780293400e2a0069522847003a34958a600a51007278029380149a0c84c0076a95e25c00d2a5905b0092c80192cad8940064900924003b6401daa548970034a96316c024b20064b00925001924ad8905e8d20036897824c00d225d4052e44817615cba0a85c0492e048972354b88945bc4900126c0093500da7806d2c0368e01b43bc927ddc92ee648f6e24300d1f8068ec0346e01a33b58a7d8052eb228f5614300c9f8064fada27b3012f92895c8449e3c2460084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c0102e0081500409dac912be2d144160024aa007150016a81845494920060970074a800954ada2f511176d26b36835100da680ed240368a03b41b392ed989540549b6524901522ca0906c82b36315101ca68065240728a019410042e8021540109a0084900422802106c229954154 13 8191 6 63 11 2047 21 2097151
def cc_53_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd03862b080e081c0037e06fc05f01b90b3e6946724093e147808e811c8139005c2cb011502290252007858e811c022e143450503090210041810006 0x2e2261a2364d012e006960034a996250cf926006912dc2819e12801c920068d33248001a48cc012660913326a801a4401c920020a32e0499c35acd9ab006d280368d9a25e0252d01295b2c4a401a4e00d250069180348401a3e00d1e80e4f40726a0392d0149480e4940524200839004188020b401052008250041080717c038bc01c5b0262d00715c038ac01c53d6a29006d7c036b601b5700da9806d3c0369c01b4dd512fea096f464af9d25300d2780a9340349601a4900d23806914034879524100d1f8068ec0346e01a3301caf80e56c072ae0395300ca78065380729a0193f00c9f0064ec032720193300c9900e4c6d82600392f01c9580e49c072460085f0042d80215c010a60084f0042680212c01092008470042280210c010820083f0041e8020ec0106e00835004198020bc01056008270041180207c0103a0081b0040b8020540102601a54ae92400e912d22d80496401ca656c520072880494000eb20069529649003a44b40b6012590072980494801ca256c500074880294400d22006490302b99145800e2a640960074a979244b38b6012590052b98f158c70aa00a540074880394400d220064902c2798c35c00daa5dc9531647003a34970a600a510092798a138c489a0124c2ec26975134ba1220125500526800818c300a60cd42e64898716c014b400a5930a2c16615c024aa4b44f005269722449489e6044d2e248970134c09aa5bc513068c96e2549409e6084e30026813130 15 32767 7 127 11 2047 21 2097151
def cc_53_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe711ce03784ef00dc05b8037006c83bf357e02f415e80bc03446a34aa14b41024e6898092811e0e3a045838b00150228044c0828e020604000408001 0x6e09b0094c9bf15c00caa0064b0092513b12400c9000ed936e4d804a64de8ae006550032595b12802492006480056a801a5401d2a0025500328801c5e00e2e806d74036aa01b4d00da4806d1403683bb259dd12880a9377249202a45d9120ee05676e2a20394d9d8a480e516b62820085d0042a802134010920084500420812d500346815128da9af6d0d480369401b46d992f012968094adb225200d270069280348c01a4200d1f0068f5ae27235131014968304a40524a321210041e8020d40105a00829004128020840749a00a4a00d23006914034894515e024ad01255ab62a40194e01ca683c4f80527402936190990024b80125a0081d0040c8020540102201c5f00e2d80715c038a7cb35fe41adf14d5f806a601b4f00da5806d1c0368603a5fdf12d80e95f784a601a4f00d2700e9340348e01a4500d218069080747ed623b01d1ba408cc032bfb615e00cad806568032ae0495600ca98065480328e0194600ca28064ff6227c0193b00c9d0064dc0526c0193300c990064bf6025c0192d0042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b401056008270041280208c0103e0081d0040d8020640102e0081500409802044034b801c5d00e2a806d78036ba01b4e00da5006d1803685ac25dd312a80a8f75c47202a35cb11880e574072aa0393d01c9c80e4d40726200859004288020f4010720083500418806d52f428004c68d6230007173568b001c54016285e44c2f028002b5cce1a86a4970034b001a54025285dc5033246174130ba0980071b0058d001c64d3a300131634c8a001b6cd29b0688940054999b24001cb6690582e6261a124ccc9205c84c3424a971130 15 32767 7 127 11 2047 21 2097151
def cc_53_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1015e0ab80d700a31746026c44d809213240240148008d071a02300b91a27964e009c00f881f003e005c40b0115021c1c38006020b0216000058000 0x1de35c015aa05cd13be8d804c64ee9b2750d2005689dc25c00d2a00e933a0491db24401d2000ed300569012344015a074c92005489d913801c9a006d53a469002b44015260c89200548803a40eb89400e490096a803a3400da20028d0072481724cea9af750d4ba669dd2342e892f012968094add0252091270069280348c3224201d1f00e8f40727a0393500c9680a4a40324a029210041e8020d40105a0082900412802084038bff045b00e2bfb914c076bfea35e01dad80ed68076ae04b5601da980ed480769fb034e01da6f9c97fc64b7e0257ed129f6093c0349601a47eb12180e8fc0547a03a3be791c80e8dc0546a03a3301d1880e57c072b60395701ca980652c032940394900ca3806518072860394100c9b8064d80326a0392f01c9580e49c072460085f0042d80215c010a60084f0042680212c0108e00845004218020fc0107a0083b0041c8020dc0106a00833004188020bc01056008270041180207c010360081700409f35160038a80295c00cac730550032a1b513c0149a728d70036a9bb16c024b20124f003271c913400c9800a49388481c335001d3671c9838c2d801968014b2006583882b8029540a89270d1938447003a34dd0b60125936829802944d909e0064e38226801930 15 32767 7 127 11 2047 21 2097151
def cc_53_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa015206a00d400a703480e8815081a1014006741c98a49949201044208038127000d419a801b3436006c00988130026004c005880a0212040838002 0x7f8951fb1247ec511fc2541444f1fa13400e950009247d8491f61447dc9504913c7d44d202364140931ff2441dc5b1fd15c7e4551f813c00a4b0008187d00525a45f01316c04c5796514e5835f012d6c04b5795cd4e5234f934d2e49347910d0c03a5f00e97404a5b01296803a5701295803a558d495003a4f6f092c03a475ec90c03a3f3608ec03a372448cc0395f00e5780395d8cc53e2d14e8a052c0194a89851c0194685450d3114284c4fe0b13e8184ec0293a8104dc029367cc4cc451320124bc0492e0124b40085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020740081b0020640081700205400813002045ed46c01319003b4c012d214334400ed01f113800e4d001d647b11b004c6400ed315b348012d1003b407bc4e00393400715000b5400e4d003c5e00f175ed3597b0d4401b4d50cd2401b4556cd05e625977c94402a4d7ac92402a457409040395d00e5540194d00e5240194500e5040085d0021540084d0021240084500210402b5c00ed61e935400ad41d523800a8d1e815800e551e646c01319003a4c012921e524400e901e412800e49002b4477894001c6c789181e136c00ada002b6400ed81dd25000ad5002a54 15 32767 7 127 11 2047 22 4194303
def cc_53_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa1aa0a81a239e29c19c09a194380a8007847807427217016e16e06c139a3803613412e32262011841800c6082080004 0x21d2690e9448792a27a5321c28801e54002924304d2182890ca544dca642e512246c8a125c8852a2c65b21f2990d9448689e0034b0008310b01485132410520502800153400baa0018d01646906a300591c41ad12126bd08b52841a541ed1803cbc0165a00b2b00794a0e49c00e4a007234189086f47c2823d3649c8c04c402a5a0252900a928094840087a00435002168010a40084a00421828ae4004d003ca80153400292412d92084980164433cb640e4f06f25900920815320a453002a70ff9308051a406571fe298fe1440020c3ee051fb268fb0148052a3f451200278fa814 12 4095 5 31 10 1023 21 2097151
def cc_53_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xe807307807bc1de06f03703ac3d2140a6000f047803a09c82e016e09d68e80701360980c90c4411a20d0038c1420a00110080001 0x8f80523b2308fc5323d1408e4492392348ecd123a1288e04900094600251403b4f00ed2c03b4700ed0c03a4f00e92c03a4700e90e4223f9008ee3c2378dc8cc0394f00e53a3614d8d04fe2b13b89c4de241338504be0912b81449e0212300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081d00206c00817002054008138d09922a1585085400194400715000b4405cd120d23005c9323245e8c514803b5e006d6801b5600ed495b34e508d363024d8bc91402a3d8b88e402a358308c5bd1495485040193d0124e4019350124c40084d0021140083d0020e4008350020c62c15c88851003a54006510009248acd922a25c006951b716c8a44f15b12c88c4c22726450c57001948884502232448945722013c8784d0008188640521d124860052232548885321c13485c05220254 13 8191 6 63 11 2047 22 4194303
def cc_53_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1038006d85344e5f12aa29304a10a40047c08f409e8032166008b8116812d00442c84090011b0a222838186810c0214081030200020404000010000 0x8e85023a140994d126326c00e9a003a6497c9825e25c012952371509744a00392400f17c03c5e01317403b5f006d7403b5b00ed6403b57006d5403b539d0d4404b4f012d2c04b47012d0c03a5f00a97403a5b00e96403a5700a95403a539c894404a4f01292c04a4701290e6f23f9b08ee662379708cc0395f00e5780395d00e53c0394e00e52c0394900e50c0494200e5063514000e4fc0393b00e4dc0393300e4bc0392b00e49c0392300217c0085d00216c0085900215c0085500214c0085100213c0084d00212c00847002114008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081d00206c00817002054008130129922925800e9500195c56c560039540065423214c00651004d640129921a24800e9123115c0065500394c0065200194456c50004a6481c96003a5400a5706f15800e550029508484f00293401319004a647e08e003a348445300294400e4f00293800a4d06f13000e950029540129500292405c5325646c0131924226495492003a448c05700195400a5325414894c5100294000e95001954012950019240584f25136c012d92402649408e003a34840530029440064f24f1389384d0019308fc5523e1448f49500194400a4d00081892c052483408f09924c15c006560019549285422f14c0065120f13c00a4d23b2548344f2461348e895239144918d1238154921152372648304f2471389144d01313090cd7003b5490497003a54 15 32767 7 127 11 2047 22 4194303
def cc_53_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc01c46b8807002e001be0714d58156596c80528d24812f345c04b409307250248047438e801c0236046808c810b1c100c200038106020c001408005 0x1316804c56006d7803b5a00ed5801b52012d3804b4da009267f24100a8f67e23900a8d6792316fc5255e1410064f53b1390064d55b131002134008450020f4008390020d400831006d1001a340544a004b5a012d5a7c34e9ecd0802a5e00e96803a5600a94a7a24e00692801a469e490804a3e0128f4db1391c84c40292d13c4a4029251bc4840083d0020d40082d0020a40082500208403a5d00296803a5600e95403a5400e5780395d50c5380194a0065195b1421484f80293a00a4d86f1320024b80092d002074008190020540081101317c04c5b01315c04c53012d7c04b5b012d5c04b53a30d3e8934ba18d1e8134300e97c04a5e00e97403a5700e95404a5301294803a4f6f892c03a475f090c03a3f3688ec03a372488cc0395700e5580395501253e7d14e01252c0194a01251c0194601250c049420124fe7813e0124ec0293a0124dc029360124cc049320124be7712e0124b40085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020b40082b00209c0082500208c0081f0020740081b002064008170020540081300204403a4c01316804c56006d7804b5a012d5801b5200ed3803b4d9c49366924500a8f67523900a8d65f23100e5340394500e4f40193900e4d401931002124008410020f4008390020d40083100e8e004b5a012d5a6e34a9a0d1802a5e01296804a5600a94a7324e00692801a4697c90803a3e00e8f40393d00e4d40392d00a4a40392500a484008390020c40082d0020a40082500208403b4490c54001c6c9c51827036c00ada003b6400ad824215000e8d24115000adb26e3609b49b001a6800e99001a609005423d1309888c2622308f450001c6c00f1a001c649ad18004c589a914001b6c9a4d8002a6c9a0982652308f05400394c99c5026425c9889423b1409908d2610249848d262344012950039240020a260024 15 32767 7 127 11 2047 22 4194303
def cc_53_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9801300260048088f031c061c3c2828305060204140017f02fe01d0594cb290052008441080210032206008b81100e200038106810d00042c0800002 0xa7916001c5400e97001a58a7495001a50a704a003924006d52952400131a29a4600071729945800715003c50a508c002b4400a91001b440068d295348006d1018454060972974580071529635800ad5294344a4c9b004a6400e97292258a4495003a5000f17e7745e00f176b135f012d6c04b57abcd4c03b4f006d3403b4baacd2403b47006d1403b4300ed06a925f01296c04a57a9c94c03a4f00a93403a4ba8c92403a4700a91403a4300e9069f23fa6c8ee98237a408cc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0392f00e4ac0392700e48c0085f0021740085b00215c0085500214c0084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204e8e46c0131900294c0125228d14400a5027c13c00a4d28b36c012d928015c0065500193c0124e28a1340064c001924a148c28434000e97288250a1c5700195800655004950a145300194405449284454a0c8e003a349fc570019549ec530029449e44f004938a084d00493000ad1002a44 15 32767 7 127 11 2047 22 4194303
def cc_53_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3018407040e080c0037a0ef00de00bb03700eb85324a6400b82170029895300a00d4001b1a36005c20b8012892500440c880041a080010002000008 0x2be344aec492bb234af0d100b128ae8492b7124adc8d2b83440144a2b6124b091500a238afc8d2bd16cae45903c15c4ac5300393c002062b501400717f0c45b00715f0b45300ad7f0a35b00ad5f0935300ad3c02b4d006d2c01b4a006d1c01b4600ad1707344c1497eff25ebdc96c04a5abd495c04a56b8c94ece25200a93c02a4e00a93401a3f0068f801a3da4057e8115b97055e4415375853c0194b00651d7d1433e04fc0293b00a4dc93133b2c4bc0392db204aec6129b1049c03925ad048c0212100217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac0082900209c0082500208c0082100207c0081b00205c0081300f17001c5851515001c50ab8d6001b54ac852003944013192ad45800715001b5c56cd6001b5400ed42b013800e4d001c54002d1003934ab917aad452514d7801b5a006d595b35200ed3803b4da789269724100a8f6ac23900a8d69223100e5340394500e4f40193900e4d401931002134008450020f4008390020d40083100f17002c5816515002c50a9896002a54aa852003944012d92a535800ad5002a5c1bc96002a5400e942a812800e49002b540028d003924a98d7aa5352a84d3a9634216497802a5a00a9586f252a9093801a4a00691a9224200e8f803a3d00e4f40393500e4b40292900e494029210020f4008350020b4008290020940082100ed7002b58a88d5002b50a8496002a54a804e003934 15 32767 7 127 11 2047 22 4194303
def cc_53_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00ba3b43b40b40b40b40b40a86a80a80a80a80a809c69c07167006e162662060158456123a2011841800c6082080004 0x28d2d7124b4c090039240020a2d2024b64572d814cb5c4f01512c002062d1014b54572d414cb4c4f00092cb48062d1014b8897ae125db8093adf24db788fadd23d00e4b6dc12ab6c4a6da128b584980392500e490131210020b40082a0020a400828b4009800825b3c09000821b34932cc4543b0971d224c0c88f2c913800e4d2c0124b29152c923c0288c0039340545228325a974959d724e450908f923e0888cac715e0125680495691c5480294e0065280194600a5080193e00a4e8029360064c83212e0284b40082d0020940081d00206400815002046c1120b151500c23c00e4b2bf120b048d2be15caf0552c314c002062b8014aec512b7014b04d12ba154b004b2b6014 12 4095 5 31 11 2047 22 4194303
def cc_53_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x84104600bd3746e81b23065e2ad1582564648c0fa1d23646c0d0991320604a99412804c48186a0c00cc18003 0xbf8932f1254006d1004a5400291001b4401295000a340544a0039240020a2f9024bf5152fc36c012d92fb25cbe8932f823cbc8902f6344b889b004a58bc0942f2354bd0932ed128bac49000828b9c092ea124b98092f2344bc4972e9124b9409001b4400291001b440028d2ed344ba8912ea234bacd12d925cba4952e6244b988d2e7344b54972e5254bcd152e136cbc0d92ef25cbb893004a3cbb04a2e81240020a2e4024002952d9124b5409000a44b60492d4024 11 2047 4 15 11 2047 22 4194303
def cc_53_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd04bd000cc08cc00c789c780c603c600b91aae95ae80a19a7c4b7b816e9a6e01611a3a4e3589308a2c09270a260211a911800f840f800e820e800d820d01001a 0x1c5fc9d16c01c57c9514c02b5fc84d7802b5b00ad6802b57012d5802b5300ad4802b4fc54d3802b4d00a97c02a5b00a95c02a5300692c01a4a00a92401a4700691802a4300a90401a370068d801a35a7c57e8c15b9bc55e5215376053c0194b00651d7e14300a4fc0293d00a4ef1f13900a4dc0393500a4cc0293100a4bc0292b00a49c0292300217c0085b00215c0085300213c0084d00212c00847002114008430020fc0083d0020ec008390020dc008350020cc008310020bc0082b00209c0082300207c0081b00205c00813c64db004b64c7497001a540068f004a38b788d001a3000b1931836c012d931b25c00695001a3cbe08e004a340068c002b5400295001a4400717801c5d006d7401b55006d3401b49006d1401b41c649671825100a936de24900a916f8241a2c5665115100e5371714900e5164f14100217400855002134008490021140084100ad3400b4a006d1801b45006d12e225e01296804a56be094801a4e00a93400a3e0028f40392d0304a4039250c84840082d0020a4008250020869c25e94094801a4a006918fb23e0d08cb1415e0125680495693c5480194e006528019460065080f13e00a4e8029360c84c80192e0064b40082d0020940081d0020640081500204401c5f00716c01c5700714c02b5fc70d6c02b57c68d4c01b4f006d3802b4d006d1c01b45006d0c01b4200697f1625e00696c01a5a00695c04a5600694c01a5200691c01a4600691401a3fc548f801a3da6c57e8915b9b055e4d15300653c0194b00651c019433e84fc0293b00a4dc941330064bc0192d0064af1312900649c0392500648c0192100217c0085b00215c0085300213c0084b00211c008430020fc0083d0020ec008370020d4008330020bc0082d0020ac0082900209c0082500208c0082100207c0081b00205c0081300657001c5d00715401b5e006d7401b4e006d2801b46006d0802a5d00a95402a3d00a8e402a3500a8c69a15d9a85540393dc444e4039359284c4008590021440083d0020e4008350020c401948a2096a6725600692801a4600a8e802a36c3c5780495a01255a4a1520065380194a0065180194200a4f80293a00a4d8029320064b80192d0020a400821002074008190020540081100717c01c5e00716c04c5a00715c01c5600714f10452006d7c01b5b006d5c01b53006d3c01b4e006d3402a5f00a96c02a5700a94c01a4f00693802a4d0068fc01a3e0068ec01a390068cc01a3200a8c707230a6057e8615b99855e4915300653c0394d00652c0194900651c0194500650f0e1410064fc0193b0064dc0193300a4bc0292b00a49c0292300217c0085b00215c0085300213c0084d00212c0084900211c0084500210c008410020fc0083d0020ec008370020d4008330020bc0082d0020ac008270020940082300207c0081b00205c00813006d52fa34800ad130426c01299002a4cbe092002a4401290001d64006d52ee34800ad130326c01299002a4c01292002a44be090002c54becd7001b54c089b004a640068f2f82380068d004a3000b19002c54bbcd7001b54c049b004a640068f004a380068d2f82300028d800a35006d3c01b4b006d1c01b43c1893efd24bbd891ef32430068fc01a3ec208f69414fa1052e6514792050c0193f0064ec019370064cecc12fb284aec5127b0848c0084f00212c0084700210c0083f0020ec008370020cc0082f0020b40082b00209c0082500208c0081f00206c0081700204f06344bf09a2e126001295001c54002d5002b540029501815cbe117ae145dc10d6703351006d3402b49006d1402b41c089670125100a93401a4900a91401a41a4c5765e15500e5370014900e51647141002174008550021340084900211400841 16 65535 7 127 11 2047 22 4194303
def cc_53_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd309a406e0d5b81b3096602b435582ab014e129c05301a5034a02900d083a00340027c0ce0392149129200200840006e24dc01a0334003468680001a 0x340464cfc8f04d23000e4d015138aa0979f82527089299e2463f48f85f23200a5780395a00e55802952cf45380194a006519821420124f80293a00a4d8049321bc4b84d12d0020b4008250020740081900205400811cdc4833b46413c8f00392ccd448337234ce45733414ccc851000818cb805331134cb405337354cc05133612ccb005334354cc449331244cc8d504e128cc04932d124cb49132e3541204a32c124ce11904d238cd48d07916cccc5732f1548445300393c0020632b014d9517c04c5b01315f6445300ad7c02b5d012d6c04b5a00ad5c04b5600ad576235400ad3f1a34b00ad1f0934300a97c02a5e00a9776024fd7093b5724b00692b5524700691b44243b3890804a3f0128f804a3da9c57c0495b01255e5715376853dc014b67451d7f1433f04fc0293b00a4dc95133d044bc0392dcf84af3c129ce849c03925ca848c4512100217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac0082900209c0082500208c0082100207c0081b00205c00813c911b004c6400ad3004b48b80d1002b40ca08e002a340075932346c01319002b4cbe0d2004b4400ad032623800a8d001c54002d5002a3400b17802c5dc90d6723351006d36e0349006d16f834100a97402a5500693402a4900691402a41a385665615100e5372214900e51654141002174008550021340084900211400841a8097a552527649392324200a8e802a36c805780495a01255a541520485380194a0065183214200a4f80193a0064d80293200a4b80292d0020b4008250020740081900205400811 15 32767 7 127 11 2047 22 4194303
def cc_53_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2aa177a7607417216c36065e15645604a64624603e43a23a03813613603412e32c12c02a124310a1000e1026020001 0x715000b4405c5335f45ed7914802b5e006d6801b5600ad4af834eb7cd371b249bbc90401a3d0128e401a350128c5dc14d67c5140393dd744e4039356084c40084d0021140083d0020e4008350020c75b25cd4491002b5400691000a34d691935935c006d531826cd60932f823cd488c356364b8097001a48d4090352344d509734e128d3049000828d200934b124d1c09352354d449334a124d1809002b540028d34e354d2c8d34b244d30d52d824cd2891347234d1c91348354b5093346244d4d192df35cd40d530126cd3c93001a3cd344a3491240020a345024d0c973424643cc9b2a524c1bc8f33f13800e4d336124 12 4095 5 31 11 2047 22 4194303
def cc_53_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9041c6e29ed94f68079443ca01dc12ee007641bb201bf34df80694d2b52d5a00a01a4acaa56011134634b314095668aa02481a10a7072242f14168201148080000080000 0xe0515134138dfc4d38b5644e4923882445a05b23115c00e5338613ce084d000818df805001c5f00717404c5b01316801c5701315801c55ec515001b5f006d7801b5d012d3c04b4e012d377825f01296c04a57d9094f2524f00692c01a47c2c90fae23f00a8f7ab23bea48e7a723700a8d797233b388c6af15f01256c0495796454dee14f00652c0194764850f9413f00e4f79113be3c4e78d13700e4d77d1334c44c50012f3704acb712725c48c0085f00216c0085700214c0084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c02c5c007162e245400714377358006d537b24800a91004c64dd916001c54006d72f8358006d5002b50de48e002a3400715000b4400a8d37745edd914ae235e006d6801b56be0d4802b4e00ad3402a4d00a91402a3d0068e402a350068c5cd1496445040393ddd44e40393563c4c40084d0021140083d0020e4008350020c6aa25e81c949e824e64090802a3a00a8d85915e00e568039561bc54b7314e0065280194663c5080293e00a4e80293600a4c80292e00a4b40082d0020940081d0020640081500204402c5fdb917802c5dde8d7c04b5b012d5f7835300ad3c01b4d00ad2f7434900ad1c01b4500ad0c02b4100a96c04a5a00a96402a5700a95802a5300a94402a4700a91802a4500a8fc02a3b00a8dc02a33aa457c0495b01255e5815300a53c0294d00a52f7214900a51c0394500a50c0294179c4fdcb13b6a84dd8d13300a4bc0292b00a49c0292300217c0085d00216c008570021540085300213c0084d00212c0084900211c0084500210c008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081301316804c56006d7802b5a00ad5801b52012d3804b4dc74926fb2410068f6de2390068d6f82317285258c14100e4f77013900e4d58a131002134008450020f4008390020d40083100ad7400b5a00ad5802b5500ad5002a5e00a976e024e00692801a46be090800a3e0028f40392d13c4a4039251bc4840082d0020a40082500208404a5a012959e424e62c908ff23e1c48c80395e00a5680295600e54b6d14e006528019466285085213e00a4e8029361bc4c80492e0124b40082d0020940081d0020640081500204404c5f01316c04c5701314c02b5f012d7802b5d00ad5c02b55012d4c04b5200ad3f1c34b00ad1f0a34300a95c02a5600a95404a4fdbc93804a4b00692804a4700691804a4301290804a3fdb88f804a3d01257c0495b01255c0495378c53dc814b6a051d881433f84fc0293b00a4dc961330124bc0392d0124af6c12901249c0392501248c0492100217c0085b00215c0085300213c0084b00211c008430020fc0083d0020ec008370020d4008330020bc0082d0020ac0082900209c0082500208c0082100207c0081b00205c0081300a53004c5a01315801b5e012d6804b56006d4802b4e00ad3402a4d00a91402a3d0068e402a350068c5e214d6945140393dda84e4039356144c4008490021040083d0020e4008350020c40293801296804a5671c929a424600a8e802a3600e5780495a01255803952da05380194a0065198514200a4f80293a00a4d80293200a4b80292d0020a400821002074008190020540081100b17c02c5e01317402b5f006d7402b5b00ad6402b57006d5402b53da4d4404b4f012d2c04b47012d0c02a5f00a97802a5d00a93c02a4e00a92c02a4900a90c04a4200a9076224000a8fc02a3b00a8dc02a3300a57c0395d00a56c0295900a55c0295500a54f6715101253c0494b01251c049437804fdc513b68c4dd8413300a4bc0292b00a49c0292300217c0085d00216c0085900215c0085500214c0085100213c0084d00212c00847002114008430020fc0083b0020dc008330020bc0082d0020ac008270020940082300207c0081b00205c00813012d935835800ad5001a5cbe096002a540069435f24c00691004d64012d934f34800ad135e25c00695002a4c00692001a44be090000a4600291402b4f00ad2c02b4700ad0c02a4f00a93b6324dd848ff5a23bd588df5323300a53c0294b00a51c029437744fdc313b6884dd83133d084bf4012bcec49f3812300213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac008270020940082300207c0081b00205c00813d84d9359258b7c94001a44 17 131071 7 127 11 2047 22 4194303
def cc_53_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a419e39c19c09a194380a8007e172672070168466133a3012842801c61821801041000e10c10c00a1043021020001 0x39e344e7d152d7238e748d39a234e68d139b454b4c8e399234e95592dd348e88d130326cd7897002a4ce804a39c1240020a398024e58d73955647b0db2ad35c56cd339214800e51389134e4d5939224c4e4900039440544a2b025e868949ef24e52c908de23a2e08d80195e00e568039560065480494e0065280194601250b9013e00a4e8029362684c95b12e4e44b40082d0020940081d002064008150020478a130e395913b34c00e4f388130e289138c15ce1c4f38513400206381014e1049380014e291538913ce0c4937f014e1d15384134e10d13854544e84e383134e004d380344 12 4095 5 31 11 2047 22 4194303
def cc_53_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xbecbb415b400a71aa7009a1a74cb7401671a6681599a32ce31821d291d001c8119861980190117041681099a0901070407000406030203000104010000810001 0x717fbd45e00717401b5b012d6801b59006d5c01b56006d4c01b51006d1c01b46006d177a25f01296c04a57d9494c01a4f00693401a4bf0492401a4700a91401a4300690401a3f0068ec01a370068ceb115f01256c0495796854c0194f0065340194befc5240194700e514019430065040193f0064ec019370064cd0b12f39c4acc312729448c0085f0021740085b00215c0085500214c0084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c01c5d00316801c5600715401c54006d7801b5d002d3800b4d00a8f6de23900a8d6f823100e4f53b13900e4d55b1310020f4008390020d400831012d6804b56ca0d3afa34200a97801a5a00695802a52b8093801a4a00691af82420128f804a3d3984e4a413100e4b7bc12900e494a21210020f4008350020b4008290020940082101296804a567c49395d2424248f8a323200e5780195a0065580395250c5380194a0065195b142ee84f80293a00a4d8a21320124b80492d0020b400825002074008190020540081100717c04c5e00717401c5700715404c5301314801b57006d5801b55012d3fbd34e012d3404a5f01296c04a5701294f2724f00692c01a47c3090c04a3f00a8f404a3beec8e404a3700a8d404a330128c40495f01256c0495701254df014f00652c0194764c50c0493f00e4f40493bee44e40493700e4d4049330124c50812f3904acc112728048c0085f00216c0085700214c0084f0021340084b00211c0084500210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c0193c012d6804b56006d2801b4600a97804a5a01295802a5200693801a4a00691801a420068f801a3d41c4f4bf13500e4b7b712900e4949d1210020e4008310020b400829002094008210064a004a5a01295801a4a006918e323a2f88d80395e0125680495600e5480194e0065280194600650bb513e00a4e8029362744c80192e0064b4008290020840081d0020640081500204401c5f00717804c5d006d7c01b5e006d7401b4f006d3801b4b006d2401b43012d0801b41ec4d0001a5f00a97401a5b00696401a5700695401a53ed894404a4f01292c04a4701290c01a3f0068ec01a370068cc0195f00e5740195b0065640195700655401953ed05440494f01252c0494701250c0193f0064ec019370064cd0512f3844acbd12727048c0085f0021740085b00216400857002154008530021440084f0021340084b00211c0084500210c0083f0020f40083b0020dc008350020cc0082f0020ac0082700208c0081f00206c0081700204c00b46002d1401b4f006d3bb234d00693c01a4b00691c01a43ebc8ffad23bea08dfa523300653c0194b00651c01943e544ff9313be384df8b13340c4bcdf12b2f049c9b12300213c0084b00211c008430020fc0083d0020ec008370020d4008330020bc0082b00209c0082300207c0081b00205c00813ec0d73af564c8cdb37635cbe0d33ac24800a913a3234eb5593ac34cb74d0002a440584f37935ed3cd4b2634ebb8d0801a5e00a96802a5600694804a4e00692801a4601290af823eb748f50213d2e44d40392dea84a4039252684840083d0020d40082d0020a400825002087a4230ea1592de34c00a8f3a2230e90d13a625ce844a39f1240020a39b024e784939a024e91153a323ce7449399024e851539e234 16 65535 7 127 11 2047 22 4194303
def cc_53_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00d69a001a 0xdedaf6b0d4801e9400f46b892f00596802cad7c2520072700392801c8c00e420071f0038f4e92725493100e96f844a403a4a539210021e8010d40085a0042900212801086b24bd14a52007250039190c47c54232514af00756803aacad952006a700352801a8c00d42f009f0054e802a6c53932006970034b40085a004250020e8010640082a00411 11 2047 5 31 10 1023 21 2097151
def cur_53 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_53_30 (Nat.sub p 960)) (cc_53_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_53_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_53_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_53_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_53_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_53_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_53_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_53_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_53_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_53_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_53_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_53_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_53_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_53_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_53_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_53_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_53_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_53_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_53_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_53_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_53_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_53_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_53_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_53_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_53_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_53_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_53_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_53_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_53_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_53_0 p) (Nat.blt p 32)
def f_53 : Nat → Nat × Nat := unpackForestF 0x7844a7bf493e013eefca4802d3fb969dde129ee51cf744fbb927200b4bedc94f68947b527dda151005a3f64d377d8a9d835cebeb26fa8ffacac9d634cdf51df544a77d473d4564df51bf4c97398ac9d1c54e8d1e730d13a18a9cc128e762a73cd139d469cc124e662a734d1399469cc024df519f2cd7395ac9be93fe4ab27249337d277c813edf49cf1d5937d26fc615cdfab271315389279bf244e1e2a6fc4f3838a9c2344e0c9a6fc4d37f8a9c0344dfc9a6fc0537d26600b43ded246e4d7f79471b9353dd62f6eb14b75273b9349dcca76e45240149fb8139db1276d88fb6d29db612900525ed44e7676a3b414ed9ca880291f2a8bf95453d8d26e54d53616c99524fd762f6bb14b5d2739524ed6d2e6b1193586b9ac24cca925eacd932a48faa25cd16326a2d5351499a2b54d152669cd5345251a5354d2d2269491345249a3354d1d2268c9134504995243d0d2e6851932a25f9fc64cfd1e6544af3d29d95129cee3265449f392b995c64cd9aa66c4b32b4699a354cacae660d533148998124cacaa658d532d48996124cac0a65448c0148794238c7e2de4c8e31f8a791359c89a8e445271f6bd9015ec7c9c8028ff1d4b989b5bc6d2e626d4f174b38ba51c5ca4e2697b1347d8a15ec4c948028ef1127387452c3caf61c5040146f5a45bad229d68d6eb46a78423dad1a260cd12b44bf80359c01a8e00967004a380149ad12f5fc932f88a97c36cbe12e5f0932f90497c23cad12ddecd12b44af7a24cb922a5e2d12f14b972364b912e5c8932ed68972128ba5a25d48d2e94a972124b95a25cc8d2e54a972024ad129d9e97acf4bb67a4eb3d26d9e8facf47b6792ab3c94d9e4a2d72b96b94cb5c9e59e49ad12b96894cb449e5a2062d102967826b3c1256894acd49966454ad097d93152c94795a12bb1caf5684a6c58a95a127b0ca656b152c06896012cad51a57cd12b52d95d344aed1a574492b52c95b344add1a56c492b50295a12300519d64522906bf58138a41a9d5917aac8a556239a41a4d54522904bf54128a4129d48d7aa46a55224ea4124d40d52a04b150138a411fd391629c4a94e128a411dd33182998b148237a462c522d629569148b44a4536522962914a948233004a7d1b1b28d2893bb4fa29b65144d27769743a50a1cae4eed1e8529941454a091c5044d2776873f2499f920cfc8e67729d3cb4e9e5a14f293a794853b93e9dc9700252e754732e3519cd274b8946708c13836c9711fcdad826d4d92e23b99e304cf142676c133a6099ca04b88de5d68932234975364c0d126146930024975304ba9725d2512e233004a3be717df38a6f9b5f7cda9ca71b2534912994894ca23e6d3e4e6d9272389389c49c4d1f36972515c92c0a494541f368f22c549149c48cd1245268f9b4390dae46c8fe414b91b23b8f4a647c0523d2811b2378e1a24704a2394691c1248d919c6c535f34a91a2647cca7c5d17a2e8a51724d8b922c5c8e5f329d1615c8a5b245297229278f994b89d323e651e252b90b3648892a444532164a910254858a64389521d2890e144858a242c4f2174a90c14485ca242c051f32870a2647cc9fc18d7a0c6a50634a831a341893a0d689062427cc9f414572076c903a4c81c9e3e64ee054c8f993780cae3e8d92004a90013c7d1223fc951f42b8fd2547eca23f44d1f42a8fa13c7d52a3ec511f5268fa0147cc9980250df1270e7c5b7bc9c39f14deb6b2f5b517ad24b9ed79e86a8f415873d2fbc91b1e4488f212873d2dbc3181e16d8e7a5776e363bcd71db6c8eda5c76d2239e94dd9270e7a4f75c9439e90dd06bce8352741a73a0d09d04bce825273d1c8024fdcc8b0e61546c1afb92d71c9268d835b7193038c5b1b06aee215c706323828e1c1268d83536fcae36096dbd2b8d82536dd2cb6e945b7492db9596dca8b60579b26bcd93526c92f364949b027cd812e0049db5c8e5958a4d5c606ae2c32a97da94b8caa5b69230349141a46c0d21606552bb3cd91a14a8cf25c6792633c4a1954a6cb35a659ab32c979976a8cc24465c1232c949954820093743e2da1f14d8e8b0c7258638ac31c5510f6bec4b5c6251c3124e18926887b5b614b630c051852c087b57602323004e1816a8c013443da9a1ed3d0f68687a5b43d29af4d216d49ebc24c5b525ae857175028ba1505b523aded516f250b82445bc922da90d6d27a87a445ad2221e57d636b2b1b5158d2eac695563492b195958ca8a1e57961298adb5456d362b65715b278ae01456c9621e56d594888795755ca628ed5154488aa15c51d3228e57151488a394c5352229c4d14d2a8a394451c9e29091149268a415451c0a21e54d322bc9915d4c8a72645353227c9913d4c89e27a5713d298991354c8972744d13225a9a05c4d0262680f1340689a02c4c80b2640510f2a49825443c9fa50d69286ac9434e4a1a1250979296a89425243c9f24c531236a891a4c48c9e21e4ed214a88793747ca6220d511c4888e13c44122234911102d88b24445c9a22c4d1102c88813c445222244d1112688801443c998024cd0c4a8861583ae2fa129110929075c5b419b020c9b0eb8ae8225c406b2202d210148875c533fc941d6d6cfd25075b533ec941d6d2cf925075b433cdac9e6d44f369279a593cd289d6978ec8bc764523b1af1d8d48ec492762413ad270024bce86b07415431a2f9cad20e52886345b389301c45b0c68ae7015c376b21ba920dd2886345336ca618c96cd92986325335ca618c92cd52986324333dac99ed44cf6926795933ca898c578c88bc64452321af190d48c829264141318a718c4b801256623582ae2f984d20ab8b65f3602f93017c580ab8ae5c5642ee2a170d20b84905c1482ae29969174b48aa5a24e2ada9159168ac8ac5625e2b62a15cd10ad048562522ada100249ca66b053258298ac14c550028be50b4828524142520a12880145b274b613c0509d2c001457262b2130520998a84c14400a29804d6c026a60134b009a180496c024a60124b0092191c9208169e46238205a59105708902844150205a3907150832704234420c9a102d0c8125a012341fd1a00457c776ba3bb551dda48ee964774a23b9591dca88045787527837b441bd360de5306f278380141bc9600456c6d468011571ac9e0b6d10684683415c16d320cc8d05b2b83123418c920c45505b2a82d94c16c9e0b88d05d2482e15416c0a00454c462bc2315d118a708c534462982a15c118a288c4f8512882313d1189709c5104625a2405c12026090110480782402c1180b08c050022a422234008a78751683a8ac1d35e0fe2a074d483a4921d2410e8a48745040229c1c13c0c9a2064970322981913c0cc0a0644b00229618234008a385c4f01e68815a340aca603c950294680f16c0951a04c490252880f164078a603c4f01f4681012407ca203c050022860195e00cae806570032aa0a15c050a60284f0142580a01400ca9006538112a80194d00c9f01c5500327a0192e02caa0064b4050b8028540142600a0f0050580181600c0a004508012460001f 10 11
set_option maxHeartbeats 0 in
theorem rc_53 : dagCheckRootsV4 m_53 g_53 ep_53 963 bds_53 (dagTraceF m_53 s_53 8 f_53) (cur_53 0) s_53 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_0 : treeBlockF 0 32 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_1 : treeBlockF 32 64 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_2 : treeBlockF 64 96 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_3 : treeBlockF 96 128 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_4 : treeBlockF 128 160 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_5 : treeBlockF 160 192 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_6 : treeBlockF 192 224 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_7 : treeBlockF 224 256 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_8 : treeBlockF 256 288 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_9 : treeBlockF 288 320 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_10 : treeBlockF 320 352 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_11 : treeBlockF 352 384 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_12 : treeBlockF 384 416 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_13 : treeBlockF 416 448 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_14 : treeBlockF 448 480 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_15 : treeBlockF 480 512 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_16 : treeBlockF 512 544 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_17 : treeBlockF 544 576 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_18 : treeBlockF 576 608 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_19 : treeBlockF 608 640 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_20 : treeBlockF 640 672 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_21 : treeBlockF 672 704 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_22 : treeBlockF 704 736 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_23 : treeBlockF 736 768 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_24 : treeBlockF 768 800 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_25 : treeBlockF 800 832 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_26 : treeBlockF 832 864 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_27 : treeBlockF 864 896 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_28 : treeBlockF 896 928 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_29 : treeBlockF 928 960 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_30 : treeBlockF 960 963 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
theorem nj_53_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_53_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_53_1 h1 h2)
theorem nj_53_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_1 (fun _ h1 h2 => treeBlockF_at nb_53_2 h1 h2)
theorem nj_53_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_2 (fun _ h1 h2 => treeBlockF_at nb_53_3 h1 h2)
theorem nj_53_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_3 (fun _ h1 h2 => treeBlockF_at nb_53_4 h1 h2)
theorem nj_53_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_4 (fun _ h1 h2 => treeBlockF_at nb_53_5 h1 h2)
theorem nj_53_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_5 (fun _ h1 h2 => treeBlockF_at nb_53_6 h1 h2)
theorem nj_53_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_6 (fun _ h1 h2 => treeBlockF_at nb_53_7 h1 h2)
theorem nj_53_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_7 (fun _ h1 h2 => treeBlockF_at nb_53_8 h1 h2)
theorem nj_53_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_8 (fun _ h1 h2 => treeBlockF_at nb_53_9 h1 h2)
theorem nj_53_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_9 (fun _ h1 h2 => treeBlockF_at nb_53_10 h1 h2)
theorem nj_53_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_10 (fun _ h1 h2 => treeBlockF_at nb_53_11 h1 h2)
theorem nj_53_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_11 (fun _ h1 h2 => treeBlockF_at nb_53_12 h1 h2)
theorem nj_53_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_12 (fun _ h1 h2 => treeBlockF_at nb_53_13 h1 h2)
theorem nj_53_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_13 (fun _ h1 h2 => treeBlockF_at nb_53_14 h1 h2)
theorem nj_53_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_14 (fun _ h1 h2 => treeBlockF_at nb_53_15 h1 h2)
theorem nj_53_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_15 (fun _ h1 h2 => treeBlockF_at nb_53_16 h1 h2)
theorem nj_53_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_16 (fun _ h1 h2 => treeBlockF_at nb_53_17 h1 h2)
theorem nj_53_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_17 (fun _ h1 h2 => treeBlockF_at nb_53_18 h1 h2)
theorem nj_53_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_18 (fun _ h1 h2 => treeBlockF_at nb_53_19 h1 h2)
theorem nj_53_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_19 (fun _ h1 h2 => treeBlockF_at nb_53_20 h1 h2)
theorem nj_53_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_20 (fun _ h1 h2 => treeBlockF_at nb_53_21 h1 h2)
theorem nj_53_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_21 (fun _ h1 h2 => treeBlockF_at nb_53_22 h1 h2)
theorem nj_53_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_22 (fun _ h1 h2 => treeBlockF_at nb_53_23 h1 h2)
theorem nj_53_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_23 (fun _ h1 h2 => treeBlockF_at nb_53_24 h1 h2)
theorem nj_53_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_24 (fun _ h1 h2 => treeBlockF_at nb_53_25 h1 h2)
theorem nj_53_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_25 (fun _ h1 h2 => treeBlockF_at nb_53_26 h1 h2)
theorem nj_53_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_26 (fun _ h1 h2 => treeBlockF_at nb_53_27 h1 h2)
theorem nj_53_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_27 (fun _ h1 h2 => treeBlockF_at nb_53_28 h1 h2)
theorem nj_53_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_28 (fun _ h1 h2 => treeBlockF_at nb_53_29 h1 h2)
theorem nj_53_30 : ∀ i, 0 ≤ i → i < 963 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := block_join nj_53_29 (fun _ h1 h2 => treeBlockF_at nb_53_30 h1 h2)
theorem nc_53 : ∀ i, 0 ≤ i → i < 963 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 963 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := nj_53_30
theorem lb_53 : LowerBin m_53 s_53 g_53 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_53 kn_53 sub_53 gl_53 rc_53 nc_53

def g_54 : Nat := 0x1117175f1337377f
def ep_54 : Nat := 0x2202020000006480000244800060048002400480006060a0204040811121200133232201114145010040440
theorem epk_54 : ep_54 = edgePack fullMask g_54 := by decide +kernel
def bds_54 : List (Nat × List Nat × Nat × Nat) := [(m_50, s_50, 9, g_50), (m_41, s_41, 9, g_41), (m_44, s_44, 8, g_44), (m_49, s_49, 8, g_49), (m_47, s_47, 8, g_47), (m_43, s_43, 7, g_43), (m_52, s_52, 8, g_52), (m_45, s_45, 7, g_45), (m_51, s_51, 8, g_51), (m_48, s_48, 7, g_48), (m_28, s_28, 7, g_28), (m_53, s_53, 9, g_53), (m_46, s_46, 7, g_46), (m_42, s_42, 6, g_42), (m_32, s_32, 7, g_32), (m_22, s_22, 5, g_22), (m_19, s_19, 5, g_19), (m_5, s_5, 4, g_5)]
theorem kn_54 : KnownBin bds_54 := by
  intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_50
  · exact lb_41
  · exact lb_44
  · exact lb_49
  · exact lb_47
  · exact lb_43
  · exact lb_52
  · exact lb_45
  · exact lb_51
  · exact lb_48
  · exact lb_28
  · exact lb_53
  · exact lb_46
  · exact lb_42
  · exact lb_32
  · exact lb_22
  · exact lb_19
  · exact lb_5
theorem sub_54 : ∀ b ∈ bds_54, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_54 : ∀ b ∈ bds_54, canon b.1 g_54 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xa97be6d718cfcdff6976531a0f159dcd414c433a4e74b2b7cc76ee0fdbc20bd003000001 0x3ade1d6b0eb38758c38de1c6b0e350719c38cc1c63162f8b17858ba2c57162a8b14cb8a41b6f0db706dac36d41b670db306d8c36c42b5715ab0ad54569e2b4e2da6869bc34d61a670d319697c94b6aa5725298a93c54962a4715219e8fcf47a4a3b251c9e8dd946a4a332518865bc32d619670cb19657c72b6a9571ca98a53c5296294714a19e4fcd27a393b1c9c9e4dd326a39331c98924bc725651271c91821bc10d6186a04338219810c6085f042f0216c10ae08532c290213c109608470421820fc107a083b3c1d020e570700837041b020d4106808330418820bc1056082704118207c103608170409875bc3adc1d6b0eb50759c3acc1d630eb1071bc38d61c670e319317c98bc4c5d0db786dac36ce1b6315af8ad7516b67b5915ab8ad5516a67b5115a7aad2c568e5b430d37869ac34d41a670d330698c94be5a5e252e9293cb49c4a4b25249290c94844a41251f8a8ec546e4a330cb7865ac32ce196344afa657472b6395944ab9a55472a639512ca78e52d528e3943389f8a4ec526e39332497924b47256492764928e48c10de086b0c350219c10cc0863042f8217810ba085c042d8216410ae08550429a214810a2b85004278213810960847042196108107e083b041b820cc105e082b04138208c103e081b040b8204c3ade1d6e0eb5875a83ace1d660eb18758838de1c6b0e338718cf8be7c5e3e2e86dbc36d61b670db18ad7c56ba2b5b15ac8ad5c56aa2b5315a88ad3c56962b4915a38ad0c56821a6f0d358699c34c62a5f152e8a96c54b22a57152a9294c94a24a4f25268a92c948e4a452521828fc54762a371519865bc32d619670cb1b657cd2ba395b1cacb655cd2aa39531ca89653c7296a9471ca18a4fc527629371499924bc725649271c91821bc10d6186a04338219810c6085f042f0217410b8085b042c8215c10aa08536c290214570a0084f04270212c108e08432c21020fc107608370419820bc1056082704118207c103608170409875bc3ad61d670eb1871bc38d61c670e318b17c58b62c57162986dbc36dc1b6b0db506d9c36cc1b630db11ed7cb6bc7b5b3dad1ed5d86ac7b532da90ad3c569c4b4d0d37869ac34ce1a63252f9296c94ae4a5315258a92854922a4715230a90c94822a37151b0a8d432de196b0cb38658d52be395b50ab8e54c529e294b14a38a50cf27e793d1c9d8e4e4f26e99351c998e4c4925e392b24938e48c10de086b0c350219c10cc0863042f8217810b608570429ba148109e084b04238210c107e083d041d820e4106e08350419820c4105e082b04138208c103e081b040b8204c3cfc1e7a0f3b079c87adc3d6d16368b1a458ca2c610dbf06de836ec1b7235b71edb616d86b6a35b49ada0d6cc6b6535b21ad88f6c27b602daf1ed6956ac5b5215a712d34d4dc4a6d6536129a494ca4a6225309298054942a49152312904546c2a350cbd065d8b2dc396d2caf0e56472a439511c9e8e4e4726a39311c951249830f408760437021b410d8086904329a18810c2b860042f16148107a0839041a820c43ade1d6e0eb5875a83ace1d660eb18758838de1c6b0e338718c78be3c5e1e2e86dbc36d61b670db18ad7c56ba6b5b35ac8ad5c56aa6b533da88ad3d56962b472da1869bc34d61a670d319a97d94ba4a5b252c9a95cd4aa4a5325289693c9496aa472521a88fc54762a372519865bc32d6196a0cb38659832c6395f2caf0e574729e594e1ca58e524728639421ca08e4fc527629371c998e4bc7256392a1c93a64987246086f0435861a810ce086604318217c10bc085d042e0216c10b20857042a8214cd0a408515c280213c109c084b04238210cb084083f041d820dc1066082f04158209c1046081f040d8205c10261d6f0eb7075ac3ad41d670eb30758c3ac41c6f0e358719c38c66c5f362f1b17436de1b6b0db386d8c56be2b5d15ad8ad6456ae2b5515a98ad44569e2b4b15a48ad1c56862b410d37869ac34ce1a636d2fa297494b64a596d2ba295494a64a512d279292d548e4a43151f8a8ec546e2a330cb7865ac32ce196314af8a57452b6295914ab8a55472a639511ca78e534529639471ca28e50c127e293b149b8a4cc725e392b1c938e48c10de086b0c350219c10cc0863042f8217810ba085c042d8216410ae08550429b614810a2b85004278213810960847042196108107e083b041b820cc105e082b04138208c103e081b040b8204c3cfc1e7a0f3b079c89adc4d6d16368b1a458ca2c610dbf06de836ec1b7245b71edb5f6d86b6a35b49ada116cc7b6545b21ed88f6c27b602daf1ad6956ac5b5215a70ed3434f41a762d37129b4b4bc4a59252912944947a4a39251a928c512dc396d4cb60e5a472ca39621cb08e5805294294914a30e504526c29351c968e49430f408760437021b410d808690432a218810c2b860042f16148107a0839041a820c43ade1d6b0eb38758c38de1c6b0e338718c58be2c5b162b8b14c36de1b6e0db586da836ce1b660db186d88f6be5b5e3dad9ad68f6ae83563da996d48569e2b4e1da6869bc34d61a670d31aa97c94b6725725298a93c54962a4715219e8fcf47a4a3b251c9e8dd946a4a332518865bc32d619670cb18e57c72b639571ca98a52c5294294914a38a51852863941149b8a4d8526a392f1c958e49c7246086f0435861a810ce086604318217c10bc085b042b8214dd0a4084f04258211c1086083f041e820ec10720837041a820cc1062082f04158209c1046081f040d8205c10261d7a0ebb0b5b85ada2d652eb1071f838f41c760e390b19858ca2c5e2e2e86df836f41b760db916db956d46b662db10ad7856b42b5615a91ad38d69a6b4c3da526d2636907b464da2a6d10f6847b413da0129a954cc4a4d25249291494823a3e1d1e8e5a932cc394d1ca48e5147282493e1c9e924b8725239221c908e48030f40876043716188109a784a0424ae120108c0845042202104107a0839041a820c43ade1d6b0eb38758c38de1c6b0e338718c58beac5b162b9714c36de1b6b0db386d8c96be4b5d1dad92d5c96aa4b5325a78ad2c568e4b430d37869b834d61a6a0d338699834c61a62352b9a958d4aada4f3d270a92c54942a4715233690cf4844a3f251f0e8ec74743a371d1b0e8cc7464196f0cb58659c32c6395f1cae8e56c72ae39551ca98e53c529629471ca18e4fc727609371c998e4bc725a392b1c948e49c724a39231c90821bc10d6186a04338219810c6085f042f0216c10ae08532c290213c109608470421820fc107608370419820bc105a082b6c15020a5705008270413020941048082304108207c103608170409875bc3ad61d670eb1871bc38d61c670e318b17ca8b62c57562986dbc36dc1b6b0db506d9c36cc1b630db126d7cb6bc9b5b21ad26d5cd6ac9b532da926d3cf69c2b4b15a50ad1c568c9b433da1069bc34d61a670d319297c94b64a5a252bb295894a64a4f15258a91c94863a3f1d1f0e8f432de196b0cb38658c72be395b1cad0e55d32ac39531ca78a52c528e39431c9f924f8727a392f24970e4ac725239231c910e4847240086f0435861a810ce086604318217c10bc085b042b8214c40a4084f04258211c1086083f041e820ec10720837041a820cc1062082f04158209c1046081f040d8205c10261d6f0eb58759c3ac61c6f0e358719c38c62c5f2e2d8b15cb8a61b6f0db706dac36d41b670db306d8c36c45b5f2daf16d6cb6b45b572dab16d4cb6a49b4f3da70ad2c56942b4715a326d0cf6841a6f0d358699c34c64a5f252d9296894ae5a5625299293c54962a4725218e8fc747c3a3d0cb7865ac32ce19631caf8e56c72b439572cab0e54c729e294b14a38e50c727e493e1c9e8e4bc925c392b1c948e48c724439211c90061bc30d6186a0c338619830c6085f042f02174b09e284b14239610cb07e583d2c1d960e4b06e58352c19960c4905e482d24159209cb04a48231c0f8e074703638172c0a8e04c38be1c5b0e2b8714c36be1b5b0dab86d4c569e5b4b15a396d0c34be1a5b0d2b8694cb49e4a4b2d239290dd47e2a3b151b928cc32be195b0cab8654cb29e394b2ca38e50dd27e293b149b8e4cc925e392b10938e48c30be185b0c2d0615c30ac1853042782138109a583f141d8a0dcb066482f2c159609c9046381f2c0d9605c70261c5f0e2d8715c38a61b5f0dad86d5c36a62b4f71a58ad1d56861a5f0d2d8695c34a6aa4f2525b491c9486b23f151d8a8dc9466195f0cad8655c32a6a94f1ca5a451c7286613f149d8a4dc7266492f1c958c49c7246085f042d8616810ae085604298213c109c084b04238210c2084083f041d820dc1066082f04158209c1046081f040d8205c1026003f 18 262143 7 127 11 2047 17 131071
def f_54 : Nat → Nat × Nat := unpackForestF 0x2d2c523e356147f48fc4a3bb5674ae24fd22da35a124e449c421003f 4 11
set_option maxHeartbeats 0 in
theorem rc_54 : dagCheckRootsV4 fullMask g_54 ep_54 15 bds_54 (dagTraceF fullMask rootStock 10 f_54) (cur_54 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54 : treeBlockF 0 15 (dagCheckNodeV4 fullMask g_54 ep_54 bds_54 15 (dagTraceF fullMask rootStock 10 f_54) cur_54) = true := by decide +kernel
theorem nc_54 : ∀ i, 0 ≤ i → i < 15 → (dagCheckNodeV4 fullMask g_54 ep_54 bds_54 15 (dagTraceF fullMask rootStock 10 f_54) cur_54) i = true := fun _ h1 h2 => treeBlockF_at nb_54 h1 h2
theorem lb_54 : LowerBin fullMask rootStock g_54 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_54 kn_54 sub_54 gl_54 rc_54 nc_54

def wg : List Gate := [⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241312 * 2 ^ 32 + 3972581504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241312 * 2 ^ 32 + 3972581504)) (12 - 1) := by
  rw [show canon fullMask (4008241312 * 2 ^ 32 + 3972581504) = g_54 by decide]
  exact lb_54

end PEqualNP.Outside.L_meta_86667

theorem PEqualNP.Outside.L_meta_86667 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241312 * 2 ^ 32 + 3972581504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241312 * 2 ^ 32 + 3972581504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_86667.table2_from_lowerBin (4008241312 * 2 ^ 32 + 3972581504) 12 PEqualNP.Outside.L_meta_86667.root_lb PEqualNP.Outside.L_meta_86667.wg 17 rfl PEqualNP.Outside.L_meta_86667.wfits PEqualNP.Outside.L_meta_86667.weval
