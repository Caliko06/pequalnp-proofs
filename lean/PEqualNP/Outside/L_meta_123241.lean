import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123241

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

def m_0 : Nat := 0xcccc00000000
def s_0 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_0 : Nat := 0x44c00000000
def ep_0 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_0 : ep_0 = edgePack 0xcccc00000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xff0000000000
def s_1 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_1 : Nat := 0x170000000000
def ep_1 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_1 : ep_1 = edgePack 0xff0000000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xffff00000000
def s_2 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_2 : Nat := 0x175f00000000
def ep_2 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_2 : ep_2 = edgePack 0xffff00000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xffffffff0000
def s_3 : List Nat := [0x555555550000, 0x333333330000, 0xf0f0f0f0000, 0xff00ff0000, 0xffff0000]
def g_3 : Nat := 0x175f113f0000
def ep_3 : Nat := 0x48002e00000000060a000c000000001200113000000000145011000000
theorem epk_3 : ep_3 = edgePack 0xffffffff0000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_1
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0xffffffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_3_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d8289a8890188818880880186048600742474007400740074007400710671005c2a5c005c005c005b814f984f014f004f004d044d004c813d1f14d100a80001 0x192801f124002b4f002b4b002b47002b4302224f02124b02024701e243002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813000c54000a54000a5c000c5001215c00195001105c000c5e000c5d002b5d002b59002b55002b51002b4d002b49002b45002b4101c25d00c25900525501b25101a24d01924901824501724100195d00195900195500195100194d00194900194500194100193a00293600085d00085900085500085100084d00084900084500084101335c002b5001215c00195001105c000850002b4f002b4b002b47002b4301524f01424b01024700f243002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193a00193700293600193300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813001928002b4a002b4600d25e00c25a00b25600a252002a4e002a4a002a46002a42000a3e000a3d00193900193100192d00192900192500192100083900083100082d00082900082500082100084800635c002b5000195000085000093c00835e00735a005356004352002b4e002b4a002b46002b42002a4a002a46000a3e000a3d00193d00193900193500193100192900192100303e00083d00083900083500083200083100083000302e00082900082200082100081a001816002c5f002c5b002c57002c5303735f03535b03135702e353002b4f002b4b002b47002b43001a5f001a5b001a57001a53001a4f001a4b001a4a001a47002a46001a43001a3f001a3b001a37001a3300095f00095b00095700095300094f00094b00094700094300093f02b13e00093b00093700093300093200092f00092d00092b00092a00092700192600092500085f02405e00085d01d05c00085b00085a00085701605600085500e05400085300085200084f00284e00084b00084a00084700284600084300084200083f00903e00083b00083a00083700203600083300083200082f00182e00082d00081f00081e00081dc9d34fc9234bc33347c01343bc624fb8024bb35247acc243aba23fa5723b9d82379b623395314f91f14b8a914786914383b13f80113b7491377251336ac12f67d12b55f1274a312343004f41d04b3be0473a904334103f30703b2de0372a50331fe02f1eb02b14a02712c0230c401f08a01b03a01700101300001f 16 65535 7 127 11 2047 24 16777215
def cc_3_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0039e073c05d156f96dc05b40b2886402bc19740ae015b02a229400a78147108e00fc4151528045000a001302250248040910100000400000000000 0x18400193c3f24a3e24600a3e00a3d3d13e019390193201931019303d12e0192901922019213c03e01839018320183101829018210081e0081d8845f02c5b8545702c538235f7f35b7d3577a35302b4f7734b7434702b4301a5f6d25e01a5b01a5a01a576725601a5301a5201a4f02a4e01a4b01a4a01a475c24601a4301a4201a3f5123e01a3b01a3a01a374023601a3301a320195f0195b01957019530194f0194b01947019430193f0193b01937019330092f0092e0092d0185f0085b01857008530184f0084b01847008430183f0083b0183a018373b036008330182f0182e0182d0181f0181e0081b008190081301812008112305c00c5400958391542a06c1a0640805c00858380540085000a5c2906c190640c03c008383603400830120441104400c503426c01a603316c009603206c0086805064008602805c180541f05c00a5401a38302342706c170640a03c008382f0340083002a3a02a3600929009210183a02836018290182102b4a02b4600a3e00a3d0194a0294601939019310192d019250085d008550083a0083903036008312d026008252c0240181e0081d00c542304400a541f12400a5c00c5000c5e00c5d02b5d02b5902b5502b5102b4d02b4902b4502b412a25d2925928255272510824d26249252450a2410195d0195901955019510194d0194901945019410085d0085900855008510084d0084900845008410084823044 15 32767 7 127 11 2047 20 1048575
def cc_3_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409216f26e06e06e06e06e06836806806616413d43c03a13a03a03a03a03243203203203203202c32a1262222011000 0x5a66645eca8b58515b022901b4e0369b7c936a924c4245bc4820a5380ca6dd04e0309a020e4041880819010220a932c1225712401278024b2d92f5a25ab24ad5894815275524aa848c0a9080d1f01a3d03272064c698930192503074f40da9013018250303c0604a80224d35c056a130572582e474588c8a114130049e00a3c03278060640c08cf35e9c6b528d5a49a902b4e9069510d1815a101a3e0347b0c4f80c9e8192903243080f80c1ec103c 12 4095 5 31 11 2047 19 524287
def cc_3_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x800f11e03b16acd41a0ad75a0b052ba504a0941192304244f8981302604848883e0600c01803006000c00000 0xfc4d8069a2513201a6003241588f00d1c7c23403460020e3d81a01920aa478068e3c91a01a307e088020e3c01a00948ec4b806962212a01a50ea2b806541f01a00b5cde06802d33781a01c5e038bb98d3415a4f3345056833c9379124f1245ac483c05180ca2ee0460308a02d70062e01c5e038bbb0d7415ace1355056a3ac976d12cca255d44a3a45780caee805e030bb9097319286205c 11 2047 4 15 11 2047 19 524287
def cc_3_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf201e403b037404bc597802ec0dd01b9037006e005b02b601288a5004a009401240a480352819a232005420a8014021c183800681070c0e001808006 0x2a4c9f244019289e124008289d0240092e0092d018290182102b4f02b4b02b4702b43a324fa124ba02479c24302a3f02a3b02a3702a330194f0194b01947019430193f0193b01937019330192f0192b01927019230084f0084b00847008430083f0083b00837008330082f0082b0082a008279b026008230081f0181e0081b00817008130081200a344c15c00a3400a4800a50019509935e9835a973569635202b4e02b4a02b4602b429525e9425a932569225202a4e02a4a02a4602a4200a3e00a3d0193d0193901935019310192d0192901925019210083d0083900835008310082d0082900825008218e15c0195002b4f02b4b02b4702b439024f8f24b8d2478c24302a3f02a3b02a3702a330194f0194b01947019430193f0193b01937019330192f0192b01927019230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302c5f02c5b02c5702c53c235fbf35bbc357b835302b4f02b4b02b4702b4301a5f01a5b01a5701a5301a4f01a4b01a4a01a4702a4601a4301a3f01a3b01a3701a330095f0095b00957009530094f0094b00947009430093f0093b0093a00937b6136009330092f0192e0092d009270092500923009220085fb305e0085b0085a00857b005600853008520084f0284e0084b0084a008470284600843008420083fa403e0083d9a03c0083b0083a0083791036008358b03400833008320082701826008250081f0081e0081d6625c01a588925401a50019588726c01a686126401a608606c00860009404f25c01a588425401a500195883154019205a23c01a388123401a300083880034 15 32767 7 127 11 2047 20 1048575
def cc_3_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d0670194224829106401862a1027051c00700161858016003e68f803b0cec03b00d853504d013304cc02f10b4202ac08002000020000000 0x4c05400a50be26c01a60bd06c008689706400860ad03c93034ac03c5702c9d03c00a3401a38bb23400938ba134ab04c92044a603c00838b90340083000a3c0092002a4a02a4600a3e00a3d0194a0294601939019310192901921b703e0083d2c03ca502e0082d9b02c0082500822018160081500c5e00c5d02b5902b5102b4d02b4902b4502b419924db5249b4245a62410195d019550194d01949019450194100859008510084d00849008450084100c5e00c5d02b5d02b5902b5502b5102b4902b41b225da925997255b12510195d0195901955019510194d019450193a029360085d008590085500851008490084100a3400828a202400a3401928ac124008289d02400a480082800a5002a4ca7244571240082800a3c0093caf35eae35aad356ab35202b4e02b4a02b4602b42aa25ea925aa8256a625202a4e02a4a02a4602a4200a3e00a3d0193d0193901935019310192d0192901925019210083d0083a0083900838a5036008359b034008310082d0082a0082900828a502600825008210181e0081200828a2024 14 16383 6 63 11 2047 20 1048575
def cc_3_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xba017206e405c80b9017202e4050989f053e02780ce819d013a027404c84990130066003c9f7900f005e003b817700c05c46788010a0c12042008008 0x3490df35a6f1ab374979b84b4db2566d12900a939b2494d8246015210068f80347a0193900c988064b40125201925004908060f40306a0182d0041480609401042009482802212c17003468d1458682280025008a09801a506b1af354d69a86acd3352015a7348d299e68c02b426712d3349580347c01a3d00c9e8024e40326a0093100c948064859807c0183d2081e0020e40306a0183200418b1c0b80305a0182500c110060680302c0194000c9e328d299268c00a3e0051e8064e4032620192d00c953204980324a0184d00c228060f403074c703600c1a8060b403054c602600c129040900103c0081d9522f80b16e4e8ae02c53919afc84d6e3c6af1c353015a7c68d2e2c68e02b4300d2f80696c034ae01a5300d2780692c0348e01a4300d1f8068ec0346e01a3300cafc40578032b60195a00cabc28558032a60195200ca780a5380329b0414c00ca58065280328ef714600ca2b80510032860194200c9fb5c4f8032760193a00c9bb2c4d80326601932004978024b80125a0185f0042d80615c010a60184f0042580611c010860183f6281f0020ec0306e0083300c190020ac030540082900c13806098010460082100c0b8060580302a00a484c82e002161860a8008505781e2540d14407800a340049c3044d15c098940445481e0020e18006800830 15 32767 7 127 11 2047 21 2097151
def cc_3_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd62ea074059c1cc0e507088f647a03d01e80ec27603b01d80d466a03501888c406203101880c406203101880c405632b000d4001 0xda24008e1fe468029340041c006d20036a00085000da20069100349801b40720a6006500010810345e8122d405159fc8a4fd35e015ad3f0d58056a401b4e00da6bec935b2492cf2457d12080a8f5f2472f8235015188065340129201945004a08064f4032720193500c988061340109201845004208060f401072018350041880206401022f405c004283c88e1e2468019380149a0020e1e006801948770a2002121da088e645872a2839053001280e304c004203d8d3dea696f3347779a1bb093dd6496ea24774921ba08fdce476e22377091980653c032960194700ca18064fc012760193700c998064bc032560192700c9180613c0109601847004218060fc0107601837004198060bc01056018270041180607c010360081900c0b80204c0102201a34 13 8191 6 63 11 2047 21 2097151
def cc_3_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc67e03c0ddc1e03ef07703b41c45e107003800be0df023b11c08e046063011415ac2d01680b405612b001d00c00408008000000 0x2402d8019686a0b2006582262b90b154830a63a8511bc278cd1348f8360021820a2b8e91546d09e0064e23a2680193000d2600a571f22a8d913c00c9c46c4d003260ca04c7209a006d008a0891925c00d28460570032b0cf15400ca800a531f02891705c004283240f0010a001c5400d2e007178038bb0334d015a4c54d14056831425d8992ab5893624493112456d120806564032a20194d004a4806514012820185d00c2a806134010920184500420806950038a001c5e00e2ec3cd74056b301355015a8c38975b84b2d425586928c309361648a0195d004ac806554012a20194900ca0806174010b201855004288061340308b0705c0042800ad3c0569602b47015a1c2493e10497062478292180a8fc0547602a370151980653c032960194700ca18064fc0327601937004998064bc032560192700c9180613c0109601847004218060fc0107601837004198060bc01056018270041180607c010360181700409806d10c40b800850 13 8191 6 63 11 2047 21 2097151
def cc_3_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd179a032c16580b1356202c405880b003600258d4b0096012c0258049049102ee68b259581250c46088410c8818023000581050c0a0004200800002 0x51f0028f40327201931a001f0020f67e0792e02e004168020680302c00a5400414003178018ba02b59015a880ad340569202b45015a0cf4966784a33924d9d924ce09165e4820195d00caa806534032920194500ca0802164010a20084d004248021140108200a5c0062f003174056ba02b59015aa80ad440569202b419c92ecc8966704ab372519b124cd4904032ba0195900caa8065440329a019450042e802164010aa0085100424802104054993024400c9415c4900127802b4a015a34cc97a644b5312569792900a9380549402a46015210028f80147a0193900c988064b4032520192500c908020e8010732e03600418cb80980104a0181e0040900b17c058b602c5701629d20d7e8c6b744357a09a980ad3c0569602b47015a180697c034b601a5700d2980693c0349601a4700d218068fc0347601a3700d1980257c012b600957004a980253c0129600947004a18024fc0127a0093b0049d0024de7c26c00935004978064b8012560092700491802488010bf3a05e0042d802168010af34056004298021480109e0284e004258021280108e02846004218021080107f2d03e0041e8020bc0305c0082b0041500209c0304c008230041100207c0103c0081d00da440c570032b12b15400ca800a531fa28801b5000428188150050792916c00cb4404590032c00294c7e0a24a01b0010c0ee134280263b40d0034b1262548a0b6430591ac2b801958928aa00654212298ec1440042c490152102b8eb1546f8a6338511b8278019389109a0064c0960a90703c 15 32767 7 127 11 2047 21 2097151
def cc_3_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x92052402480490090050e261c0438083090602080c10081030201e443a847500ea01c81b18f149e28004c089800b1016002410480090000240000000 0xad9aa002950014a15b240af9b4578d82b06b95d358ab1aa4bcd42b84b15a2540043455cd70056a04c15c00ca8002970014915836c991b4558d92aa6c154358a99a85489b2a24c000b4c0051e0020e00106000a30004980060829c4954d2460051f0028f40127c0093d0049e0024b80125a0183900c188060a4030423d01da600af9d17c058b7e345701629f88d7fb46bdd735bea1ad744d5f7a6adb9353d99a900ad3c0569db234bd51a56a4d1f3e68c02b43015a166c97f324b795257c992980a93f244978f24ac6123e189180548600a3f0051f0028f6fc2be0195bbb8ab80654c0529e0194bb78a380650edc27f6513d00c9d8064e6c826e4013500c998064c6c625e0192b00c94d8049c0324601921ac82f80216ea00ae008530142780212c0508e00843a781fd2c0fa5a07b4f02fa58170020ac01052008239f0110020840303e0081b5b00d00605c7602c00813a482a0024e28e2693d06c9b0324c80f0010713b0340041850cd428a0d9434640049c5084d2780d9350649781e0020e26e06800830 15 32767 7 127 11 2047 21 2097151
def cc_3_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8ac80c61c60c41c21c20b28ae2ac1aa1a81a61a609e486c7497407217016e16c16c06a16812bf205184161122009000 0x30a6d984364279ae60cd63026a96a350c012c5fc952ce2780193000d2a007140014917d36cb61b4128d92f86c17b35cbd1aa5e49b2f04c001b440149a5c4d100349800a3800d22006d0001481712300140c5d8d72d26b044354ba9a85d0d20056817325cb91285c0912cc278019300140c0069300347800a3400ca410c510032703d02c004100f0050014684c15c0051a0028d0982880294cb692f5b096ad64ad6a252015275a492ad048c02a4200d1f0068f40147400a3600d1a8028d0034656715e00ca900652acc28c0193a00c9cd884d8032624312600c928060b40105201825004108060740302a01b4c00d2610c4f0032616104c00d260068f07a058008200049e0028e00304001b4c005a4006d100168001a4cb109e0064c2c209800840 12 4095 5 31 11 2047 21 2097151
def cc_3_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ac1aa19a89a09819619609418488408217c37c07a15b058156142a4204204014004000f90c10a1081080023020001 0x2950014819e368ce9b0560d70016b156354005a8002163380a99a24c0052e002962b06d800b68ab1b2002d83306b197350cb036002183284998b354015265380f0056a19135ac81ab00ad380568402a46c592280a8f80547a0192900c90d380f80507a008290041080a0687e02c00a4c0052400ad70016b002b54005a8638d20056818b248c682e0021429a05802b50c59a700ad37144b589256015270029240548400a410052000a8fb1047202a3201518806524032820293db809ae1c138010920284200420d340b80505a0281a1f00b007150032a001a5cc11ae00ad40982b800a50 12 4095 5 31 11 2047 21 2097151
def cc_3_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0b9ab80b61b60b03ac2aa1aa0aa0aa07f67267016c26c068266166066033a2852802802802802042001e11e01c100e 0x3a08bdba45de79af738d779a6b802b59d21aaf30d48056a202b50e592f7289772047589236e38af7185778a2b801959250aaf08548032a201950c20a6de85177e0bdbe05dde12e6e11b3768c9ba24cad9aa002950010819d35dcb9aad6097b704ba02a4ed61256dc91805485b623e0051d0028db6a4656a12d00c94ed0494032435e05da982acbc0b401053550250041080b173448a988354015260028e005461572440152400212001051af024ab9ae6c5178058a402b4dc71a2ec097b5c4b5ad256d612900a91b4448a02a3e0051d0028d8054640294dba0a2da44b403253ab12500c9080a1340508a0282d0041480a0940104202b5cd11a400ad00054b98d05cab9ae698570032a1a505c00526002d33508bda745ad222b68d14b4469c02b4d0152700a9374229a01949220a28065074009c0284d 12 4095 5 31 11 2047 21 2097151
def cc_3_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409409029007106e16e06836806803983803802692411e31e01e01641411401401400e30e00e00e00e0064060060003 0x1699dd134ec22f6e11775069a02b49f09a280ad07c048ddf245c28aedec5549e29a01949ef0a2806507b808ddb045de12a7651b3a08c9d824ccf1aee60d57226958a346ab12b7409540549dae24aeb12300a90b6a47c00a3a0051b6d88cad825a01929ea892806486be0bb54055990168020a6ba04a00821e9a3600b182b06d9d0358dd9a85489b3a42d801960cb036002970056b9c915ce20a855cd73902b9c3150e082e002d70038b9c925ce4128710d73866a04c15ce002e003173824a1c0050 12 4095 5 31 11 2047 21 2097151
def cc_3_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd99fb2034446782cf018a2b1406182c30186030c05a0fb303660264d4c809802fc6990d0ccb19003200581880610001e043808406030a06000018000 0xa8917c02c5ba7515c02c53a70d7e9b35ba68d5e9935300ad3e9834ba58d2a95347a4cd1802b43a4897e8a25ea1c96e8025a9fc95e732569ac94e5525200a93c02a4e94c92e4b24a92491e3d24600a90c02a420028fc00a3e0028f63515f00656e2a15700654c0294f00652e1e14700650e1d13f0064ec019398704dc019330064c61a12f1444b40192b0064a619127828494019230064860505f00216dff05700214c0284f00212c0284700210c0083b7cc0e80083953c0dd4b0360020cc0083153c09d4b0267b00940181f3140780081b00605c008130ac048009587f4551f206c7bc1915805c002161ca054002141f614c6500d1f83507e85b0009607d44f1df06c0021a156064002181f105c7b8151f84646680d1f635a7d4d5800a3e0028f4019390064c40192d0064952e0360020d5f40260020953f0240060780081200315000c5e00317402b5900ad4402b4d00ad2402b4500ad05f225d7c49555824d6d8925df2456d49040195d0065540194d00652401945006504008590021440084d0021240084500210400c5000317800c5d00ad7402b5900ad5402b5100ad2402b41728975b6259558955b52517bc935ee245006574019590065540195100653401945002174008590021540085100212400841560d79ba35a558d59d835200ad3802b4a00ad1802b4200a92802a460028f800a3d0064f4019390064d4019310064a4019214b80f80083d4b80b800829002088008210020680181600b17c02c5b00b15c02c537f0d7dfb35b7e4d5df735300ad3c02b4b00ad1c02b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068dc01a3300257c0095b00255c0095300253c0094b00251c009430024fdf313e0024f4009370024d4009330024c80092f0024ac0092a00249c0192600248c0085f7c01780085b002168008577b4158008530021480084f00a1380084b0021280084700a11800843002108008377b00d8008350020bc0182e0020ac0082a00209c0182600208c0082200207c0081e0020755734c7a4530019406a0d71ea3587a0d51ac3506c4d2002b40002081af258798db1ae368690d91e53607901b000860764da1b8360558d515a25467015000b5c56cd31dd034 15 32767 7 127 11 2047 22 4194303
def cc_3_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd876326f89781b034e2a60530098048123831c08e047021890818404009f82f422f31604b005412a00d206802c21600b00484009 0x8a4d722835089cd122625c1549621025488c94002a4c884910019288344921f05c0021400281000693001a3c0028e000a340068c0019388304d00082886c09001b4c006930c604c0021000092800693001a3c0064e0531340f40d21b024006d3000b400069300193014c4b00192031813000840530090c801c00292050044858d7002b500029404b05c15c4921245884514000a401141305725000a9020e1400024f00193c0064c21835e85cd6a15356850d4802b4e84cd2a1034600ad0801a3e0068f400a390068d401a320028c400a3000656a0f15600652a0d14614c4f80193d8304b8019290064880192182c0f80183d1040f0008390060d4018320020c40182a5300980181e0060740181500604800a3400315209358820d520726c8189915825c4c8961be2544bc942013540028d000c508049020436c80cd81db26c4c89a1562644bc9820225c80095000838 13 8191 6 63 11 2047 22 4194303
def cc_3_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c069a6616606416406216206014ca4c04824804804044004003a33a03621ec1e01641221201201200a40a0043040002 0x92117a4745a91915a4445200ad6a42356904d3802b4d00a93400a4900a91400a418fc8e402a318f8534019498405140194100a4f62113500a1340084900a1140084100a0f4028350028d001c540069705014c8f0d623b3548e89b239264860972382588dc95056250002162360548b8d5000a3400695002a4c8c4910571240071422e2408b01304b1548b05123436c8ccd823226c1689a2152648c09822f25c8b49500192883c4922b06c0021822234400691000a348384d001b4000a0422525c89095001a4400a49001b408888c22003c11451220134 12 4095 5 31 11 2047 22 4194303
def cc_3_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a08e68e08e08e08e08835d65824e54e04c14c04c046346042226e2601a61a01a01621600c50c0082042040002 0x12f95c978a64ba5125c27800d2c95c0a4b051000a592b8144cd2f4d497402c9d34a4d00b2649c92a6848d33245995220059093b47d31a3d15896cc04a801a5200d2896c934b44965924800d21958132aa096404880052800bae482d5002c980163c9501235e0913048800d2893c9248051000a592925e9452d4a095a4e4a401646905228058f802c7a2a92d00694c9a49401a432602600a12801d6002ea92534800b2e48292002c80d285c00228260d1002c6800d389149a0010e1306a12185c0032648009000c9920024 12 4095 5 31 10 1023 21 2097151
def cc_3_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8638608608608228207e27e07e07e07e047c4604034003c23c03823612491e31831801800c60c00c0063060060003000 0x29720123c9e409002c509ec17000a5c9e40927e45e4c91767d35d00ad664635500ad467c34d9e8d153925d00296538255002946782499dc9067623a9d48da7415d006566151550065463914d8b4515be05d002165560550021460604d8001167225c9c09126e12499c9727025497c9726e2540024a26a36c9c4d9002a5c9bc9520924c4c88f0019289b44926c0240029526724497c491302449884a25e12499c97002a4c9908f2611289744925802499091000a349704926224c98491057124 12 4095 5 31 11 2047 22 4194303
def cc_3_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x952c5aa2830297f13ba1b54da056ba98d4c08323e19e84f407813b09d80e8274020d0f847443051708b805c02a215009880e0003 0x6945529014c9ec5100293c90c4d2a126c9449a246264a7c9828f25c9e895002a4c9089129e06c00218145254a34db2783644bc8f000a380028d1322307d812000828a200914926c7d40e28c36c9dcd913223c0028e000a344bc8c0008289b00929445400ad723f35400a8f000a380028d002a30538110008289500928635a9d8d5802b4e00ad364a34500ad0802a46a5091402a3d0028e800a3600a8d400a340064a4019215380d80283500a0a800829a5c0980082132807802812a50d2002a5c5340d29434e00ad368525a9d495802a4e00a93402a3e00a8c8019490065040293d89c4d4008490021054d02600a094c901e00a04a892689a89813125400b1529005c00214000a544bd17a6a45da44d768f355920d3402b49a38d1402b41a349668c2514e493400a494e091400a418e85762f15586053401949a2c5140194181c176020555601340084976c114008419c8952792540024a28936c9f8d920324c4bc8f28802400a8d2013540028d2791540024b28634aa14d19312569f895402a4e94492a8424600a9093723ea0c8f45a12d0064a682125006486810265740953326c9f896271250 13 8191 5 31 11 2047 22 4194303
def cc_3_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xe801d0039817300e601c80af145e00bb037602dc25b01b5036a02c4258808d491a0234046808d011a021c343805d5419442c08580050c08041000004 0x20a2bd02400a932ba24400ad3c02b4b00ad1c02b43af893ebc24baec91eb924300a8fc02a3b00a8dc02a3300653c0194b00651c019430064fc0193b0064dc019330064bc0192b00649c0192300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c008130028d002b50ad45700195000214000a34002922ab35c00ad4000a50aa4172b735ead8d6ab4356accd4802b4e00ad2802b4600ad0ab225eac496ab0256abc94802a4e00a92802a4600a90800a3e0028f40194d0065140193d0064e4019350064c40192d0064a4019250064840083d0020e4008350020c40082d0020a400825002086ab35c00ad42aa15c006542a905c00214002b4f00ad2c02b4700ad0ead24fab092ea8247a9c90c02a3f00a8ec02a3700a8cc0194f00652c0194700650c0193f0064f40193b0064dc019350064cc0192f0064ac0192700648c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02c5f00b16c02c5700b14edc35fb64d6ed5357b48d4c02b4f00ad2c02b4700ad0c01a5f00696c01a5700694c01a4f00693401a4b00691c01a4500690c01a3f0068ec01a370068cc0095fb3c5780095b00255c009530025480094f0025340094b0025280094700a518009450024fc0093b0024dc009330024bc0092b00249c0092300217ecc05e00216c0085a00215ec805600214c0085200213c0284e0021340083fafc0f80083dae00f00083b0020e800837ab80d800835a980d0008330020c80082f0060b80082b0020a800827006098008230020880081f0020780081d00a9729126c9f09924825ca90962a32549389400085000a951302440064a2a0124 15 32767 7 127 11 2047 22 4194303
def cc_3_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7974c068034f819e032c22540ca019303122a200c3817f10fe01dc431156200c40128c25004a009204a8f9500280450009811281240246048808022 0xb17f0145e00b16c02c5a00b15efa45600b14c02c5200ad7c02b5b00ad5c02b53002d3c00b4e002d36f725fbd096ef2257bbc94c02a4f00a93402a4b92c92402a4767c91402a4300a90402a3f00a8ec02a3700a8ceec15f00656ee915700654c0294f00a5340194b00652402947170514019430065040293f0064ec029370064cee712f0064aee412700648c0285f00216c0285a00a15edf05600214c0284f00a1380284d00a0fc0283e0020ec008390020cc028320020c40282f0020ac0282700208c0181f00206c0181700204c00a48adc17000858b7415000850b1c0f2b2034af40f000a340024e2db134b18132b1044b080f000838b680d000830aac0d2a9024002942d846c00b182d716c002582d606c0021a2b4064002182c503cac00d2ba03c0028d002b5cb50d52c404cabc112c003c0020e2d30340020c000b49002d0402a4900a9040184d0061140182d00609400c5e00317402b5900ad4402b4d00ad140195d0065540193d0064d40085a002166c9056002146d1046002116d004400a0f80083d0020b40082500317800c5d00ad6402b5100ad3402b4900ad1402b41adc936ce249b34916c0241006574019550065340194900651401941002164008510021340084900211400841002d7000c5e00317402b5d00ad6402b5500ad4402b4900ad06cb25db08966b4255b289440195d006564019550065440194d006516c905e002174008590021540085200214400850b2413800849002108008410020e8028360028d2bd024ae891000a340029200082800294002a4cb1cd7ac635ab14d5ac435200ad3802b4a00ad1802b42b0c97ac225ab0495ac025200a93802a4a00a91802a420028f800a3d0064f4019390064d4019310064b401929006494019210020f4008390020d4008310020b40082900209400821 15 32767 7 127 11 2047 22 4194303
def cc_3_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00c00bc2b829719609418868808617a67a07247207016466406215475405214474403c43c03a12e62c12c02c02a1015 0x317002b5c00a8e402a3100b17802c5dc00d7802b5d00ad2402b41bfc97651259690956fe251bf45740195918455401951bf01780285dbec17002b406a117002c58be515002c50002162f8054002d0002a5c944962f625400a94002a4cbd4912f346c00b1a1a446400b1800294000a9724e258bc495002a500020a2f002400ad006645c00b162ee45400b142e1064002162ed054002d22eb46c00b1a06146400b182ea36c00ad82e005400a97055258ba095002a5000a93002b5cb98d604435400ad42e503c0020c002b5c00a94000c5e003176e335e00ad6402b5200ad4402b50b8cd3802b4900ad0802b41b8897802a5900a94802a5100a92402a410028f800a3db84136e0045 12 4095 5 31 11 2047 22 4194303
def cc_3_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xef03de03b80f602ec01948b2806500ca01900b2005028a001400280050009c0908620c0c18082030401a0d0bd116022c005800b00150202500008000 0x295000a5c00314002b5000317800c5d00ad7402b5900ad5402b5100ad3402b4900ad1402b41c7c97711259c289571e251c749371c249c6c9171a2410065740195900655401951006534019490065140194100217400859002154008510021340084900211400841c58d7002b5000ad3c02b4b00ad1c02b43c6093f1724bc5491f1424300a8fc02a3b00a8dc02a3300653c0194b00651c019430064fc0193b0064dc019330064bc0192b00649c0192300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c008134c091001928c3c4900082800ad2802b46c4897b1125ac4095b0e25200a93802a4a00a91802a420028f800a3d0064e4019310064b401929006494019210020e4008310020b400829002094008210021215735cc30d7b0b35ac28d5b0935200ad3802b4a00ad1802b4200a92802a460028f800a3d006534019450064f4019390064d4019310064a4019210020f4008390020d4008310020a40082100b17c02c5b00b15c02c53cf8d7f3c35bce4d5f3535300ad3c02b4b00ad1c02b4300697c01a5b00695c01a5300693c01a4d00692c01a4700691401a430068fc01a3b0068dc01a3300257c0095b00256800957ccc5580095300253c0294e00253400947002514009430025080093f0024ec009370024cc0092f0024ac0092700248c0085fca81780085dc801700085b00216800857c6415800855c4c150008530021480084700a118008450020ff0d03e0020ec0083a0020df080360020cc008320020bc0182e0020ac0082a00209c0182600208c0082200207c0081e00207400b5c002d3002c5e00b17402b5900ad470634600ad15a824dc14927042459389046614d006527031450065040285ab8c15b0204600a1140283e00a0c800b5c 15 32767 7 127 11 2047 22 4194303
def cc_3_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5229019e1a7419c06508920a441900618a8409c146d0db406d01b4068159c1660590239ace403708dc03700dc03700dc03118b4401b0001 0x958d005533206cc741930c05c0021633f05400214000a5ccc41b31c064c440f000838cf40d00083055c11000c50ced1b002c60ce81b000868c2819000860cc01731b054cbc1713004cc8c17000a5400ad73383540024e337134cb81b31a064c380f000838cd80d00083000317000b4000317800c5d00ad6402b5100ad2402b41006534019450064f401935cd01780085db401732b04e0021372104c0021140084200a0d80083500315000848ca411000a5400a9332f2440020a32302400297000c5000317000b5c00317800c5d00ad7402b5900ad5402b5100ad3402b4900ad1402b41cc897731259cc09572e251c309372d249cb09170e241006574019590065540195100653401949006514019410021740085a00216400858cac15800855c84150008510021340084a00212400848cac118008450021040283e0020c800848ca411002a4cc9491001928c9049000828c8c09000b4e002d3402a4900a90402b4f00ad2c02b4700ad0f2824fc9c92f26247c8890c02a3f00a8ec02a3700a8cc0194f00652c0194700650c0193f0064ec019370064cc0192f0064ac0192700648c0084f00212c0084a00211f2104600210c0083f00a0f80083b0020dc008330020c80082f0020ac0082700208c0081f00206c0081700204c00c54 14 16383 6 63 11 2047 22 4194303
def cc_3_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8017002d025a00b4016802d005a00b2056402c805900ac0d04aa08040818002f419e013b027404e409a8435006902d201a403401512e053c0408001 0xa4f35e1340020635d014d5c13000840d545735415400a4f00193400206353014d9cd3f6634bd84d1f6034300a93c02a4b00a91c02a430068fc00a3b00a8dc02a33d7c53f5c14bd6c51f5a143d644ff5813bd584df5213300a4bc0292b00a49c0292300a13c0084b00a11c0084300a0fc0083b00a0dc0083300a0bc0082b0020a40282700208c0082100a07c0081b00a05c008130065200294c00a93350248d3c91002a400065234e144006480008201141300084000a900008201148d00183800ad334c348d2cd1002b400065234a144d240f00083000ad7002b5000317800c5d00ad6402b5100ad3402b4ad1cd1802b4500a97402a5ad1895802a5500a93402a4ad1491802a45bec91000a3e0028f74405dd0c1540282a00a09802c5f00b16c02c5700b14c02b5fe94d7802b5b00ad6802b57e80d5802b5300ad4800b4f002d3800b4de7097f9825be4c95f9125300a93c02a4b00a91c02a4300a8fc02a3d00a8ef8923900a8df8123500a8cc02a31dfc57c0195bdec55c0195300a53c0194b00a51c0194300a4fc0293d0064ec0293a0064e77513800a4dc02936da04d7511340064cc01931d344bc0192bd2049c0192300a17f4205e00216c0285700214c0285200212c0284a0021240284700a118008430021040283700a0d80283500a0bc0082b00a09c0082300607c0081b00605c00813ca417000c54 15 32767 7 127 11 2047 22 4194303
def cc_3_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40f10780394bca065032818c2c603ba1d80e817403a01b08d41680b401a00bc55c0aa103481800c006003001800c00018000000 0x36513400650062254df91b002c60df4db002b68dc0d9002b600064e369134df01b000860d0c1737805c00214002b4f00ad2c02b4700ad0f7a24fde492f77247dd890c02a3f00a8ec02a3700a8cc0194f00652c0194700650c0193f0064ec019370024cc0192f0064ac0192700648c0184f00212c0184700210c0183f0020ec018370020cc0182f0020ac0182700208c0181f00206c0181700204c02934002d437225cdc49406205c00a4d002934db49736c254006910029240020a002b4800ad436525c00a94000850dd117b7345adc115b6f452006d3400b49006d1400b41db893750249d2c9176b241da85780195ada45580195200a5380194d00a4f80193a00a4d801932d384b80192ad284980192200613400849006114008410020e4008310060740081900605400811d9497000a50d9057363150d8817000850 13 8191 6 63 11 2047 22 4194303
def cc_3_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d80c88c61c60c22aacaa0aa0a81a428cc8c08067e17e07c17827807807614784604604414214204014001180e1007 0xe7cdb39e364e20d7002b58e74d5002b50de84e35f134d784d1af138d740d390348e10d1002a5ce6c95002a4ce349239a24400a90379148d7051000828e6409002c5069495378028e5cdb002b68e18d9002b60e58d7395354e3c8e383234ddc4e35b134e501b00086000a9338b248e4891002a40dd85235a14400a8d002a48002931af0240020839035ae3cd5802b4e00ad0b8e25ee3496b8c256e2c94800a4e00a92802a4600290802a3e00a8f75012d0064a78a1250064840283d00a0d40282d0020a402825002085a505c00a8d002b50e2117b8745ae1915b8545200ad3400b4900ad1400b41e1096b8325600a93802a4d00a8f802a32e0853401949d2c5140194100a1340084900a1140084100a0b4028250065637435c00ad638035400ad4001938da84d34406c 12 4095 5 31 11 2047 22 4194303
def cc_3_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf69fec03b847700ed03da03ac17580eb01c4278807100d717ac06f0d5e00ba05406a7c0cf808534752ce409c803900426084010012000400004f8001 0xc5f0018bc0031760e1afc1835d0056b600ad660b9abafa3550056a600ad460b1a7802b4b00569304cd1c015a1802b418244bf03c9760692da802598144ae6f495603929c0425180449eff892dfd123bf824300547efc08edf511b802a337d22bef9457400cad8019597c82ae19c55400ca98019517c629ef8453400ca5bde1477b228a00650c0149f80193b79e26e0064cde489780192b78824e00648de182fbbf05e7600baf0c13ddf82700084b00109200210dd902100084100507e0020ed9981d0028375be06c0020ccff81780082b2a004e00208c00c0f80081b00302e00204c004ac3bd1542b00b80021609982a00085075e078eb00d1dd81a3b73507720d8edd1900049c3b613475c098eac1109781e0008383b00680020c00062f000c5d0056b200ad45da02f00085d7660b8ec41380042680083a00506c002d700062f000c5d0056b200ad44015a6802b4900568a00ad04ac12693b2493be48a4bc90400cae80195500329a00652400ca28019410010b4002165d882b00085176208c0021140141f0008320014680020a1d79af3ae35200569400ad189992f1b625a2704ac4bc94801527002a4a00548c00a9080051f000a3d0032720064c400c9680192900324a0064840041c80083100105a0020a400412800821001490560d78db1ad1383563b06a400ad38015a5002b46005684eb0979d5929002a4a00548c0028f80051e80193d0032720064d400c988019290032420020f40041c8008350010620020a400410802c5f0058b600b15c01629bbc35f7746b6ee0d5dda9a9802b4f00569600ad1c015a1801a5f0034b600695c00d29801a4f00349600691c00d21801a3f0034760068dc00d1980095f0012ba00256c004ad0009577642ac002554004a780294e00129600251c004a180094200127e0024ec0049b80093300125e0024ac004938009230010beec01780042e80084f00509c00212c0042500084700508c00210c0042100083f75a07c0020ec0041d00083775406c0020cc0041900082f00305c0020ac0041500082700304c00208c0041100081f00103c0020740152e002c5e0058ba00ad64015a8802b4d00169200ad14005a0b9f25d72c4aae20935d4124ba7245716482dd053400ca4ba614500328200a1740142a80284d00109200a11400420802a540058bc00b174015ae800b590056aa002d44015a4802b417484bae34965c312aba325173c49ae54915d10ae8019596e02aa006545d082f00285d5f60b80021640142a8028520010a2d181380142680284500508400a0e80141b002c54 15 32767 7 127 11 2047 23 8388607
def cc_3_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6ab60b60b60b608598217e27c17a17817617417406c454c5405404e34e04c14063c23c03a13812c62441e31e01e000f 0x1d6c0035a001d64003583e015c006543dc14cf7c1b000860f0013001c5e00316401c5200314400c5000ad6402b51f749357a245f705780195df6c53801949006508019410064ebd0136f681780085900614800851f001380184d0060eae003600315001b4400a4d3d1154002d7002934006d2002b4800314002b50f44d0001828f611b3d7468185193d6460f55163d4450f4cdb002b60f485b001960f4055001838f34d7002b501305704c144f389b05a268f30993cb260f285b001960002120500440020805025cf20db3c7368128d93c6360f140f0008300035b000c5c0021600085000314000b5000a90000c5e00317400b5e002d7400b5c002d3800b4d00a96402a5100a92402a41b8c8f7c2235f04137c0045 12 4095 5 31 11 2047 22 4194303
def cc_3_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc88c61c60c41b48b40b21b01ae1ae0a83a61a60a4190a8e18e08c18a18a07a86e66e06a268135a2a5243240050021001 0x8026d9000d80005361322682ac4c8002980004143ff0240016b8003160992b6000d682acac8003581fe92e3fc2507f60d8002181fc93615724400549055cd71fa8ae0019500014a8003141fba36002c6050c6d0640d91fb1362512687e84c8fcc981f912e3f12540018a800a8d0005ae3ef46c7dc8d0691191f6a303ec4587d68a0a149a0c4932001c6c0018b000714000cb40691647b62a80069700041404c15c0038bc0031680062b001c527b069a00ad25f41a2802b4179049af9c925f3122bcb2410032b4f80558348a3001945003274f484d9e509700192200309a00212400c2280084100303a00605400eb6001c6c0d22b8006541ef836001c6c7b82a8f0417000e2f001c5d00569200ad05f112e9842550032b2006545ee0a30019457820bc00617400424800841003074b840d8005ae000c58 12 4095 5 31 11 2047 23 8388607
def cc_3_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1350d2df44be807c02f80174fac055408a605441240945068a0114016982c024e149c013801e123c007408d031a0032040cb0180020204000408001 0x4e4d78dd1ad15635636a6a400ad38015a5002b4600568508096a0f92b002a4a00548c0028f80051e80193d0032720064d400c988019290032420020f40041c8008350010620020a400410802c5f0058b600b15c01629c2f35f85a6b70acd5e149a9802b4f00569600ad1c015a1801a5f0034b600695c00d29801a4f00349600691c00d21801a3f0034760068dc00d1980095f84a2bc002574004ab8009550012a6002548004a780094b00129400251c014a300094300127e0024ec0049b80093300125e0024ac004938009230010af0901580042a80084f00509c00212c0042500084700508c00210c0042100083f84207c0020ec0041d00083783c06c0020cc0041900082f00305c0020ac0041500082700304c00208c0041100081f00103c00207401636002c5c0018a800ada1801b2002b585c60980021017101a15734c0058bc00b1740062d000c560058aa00315001629002b5a0056b3054d58015a8b0034600568afbc9360d924c1a2457e6482fdc8e401518bd814d00329306451400ca080293d7a626a00a1340042480284500108200a0f40141a802d6c0058d8c00d70015a841406c0058d800b171718260008400016b800316001520002d6c001ad000b590006b0002c6c82a6b800ad420a03600086026e8d90389a0e59321b545e0018b40031589ca293ef34d005693044d14015a0c0125a7fa4ac72c918ab122be215d7ba2aaf2053400ca4c10145003282560134004249db0450010828100b4a9012c0924481c6d8a0cd80ab1322002547fe0484c95b0aa23640c36c0056c072c9720412840b16c0032c0fec1b20492e2833688106c87289b00041040035a7f86ac4e49780052d000a5636a4a400a939f99254062460054844c88f94191ebcb12d00325301449400c90a0303d2a206a4bc0b40041495502500104300d1b00051a000950 15 32767 7 127 11 2047 23 8388607
def cc_3_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb018a1b100e102c2017c12f40dd82b9057202e405c80b40b54296e7ac825900a221440238a47008a09140228045006c3c70d0d811b0002680400001 0x1108d62209aa44025c87e4b10f89502b1280008200960b80021400152643a24400346815c4921a81e001a5086805815c9421981604b24486a2910d051000c2443304409e6b90f0d621d9aa4393508704b10dc95000cac4361548640780020c00062f800c5e0018bb288d7c015ad802b599426ae00ad4c015a8c9f34f60269a00ad2c015a4c9e34793068a00ad0c015a0c9725f92c4b725495e4a129c9224f3b449b24092e45924c8a24790a48b1f490d2a920802a3f8e84771988dc01519c6515f8c42ba00656e308abc5e1550032a717053c368a680194b00329316851e2a0a280194300328200a4fc00c9dc431370032670f44bc00c95c3112700324600216e1282d0008597860aeefc1580042980085178608eefc11a1202280283f68407c0020ec0141b80083359e0648140bc0041595902700104600607c0040d8018170010270a05b1fc82a00093885c26908c1321002213203c0010706e80d00041842a3508582d8002582138ae13106c0010d05581900043042203c83e0690a91920181a000c5e0018ba00ad64015a8802b4d00568b0a09761392abb10560010ab09811800422bb304400507c0020c80062f000c5d0056ba00ad64015aa802b5100569200ad04e512e9322592ac4aa4dc94400cae8019590032aa00654400ca68019457620bc002175d88270008490010840021040041d00283600146908cd6a111ab002b4a00568c4e49789912d13125636a4a400a93801525002a460054840028f80051e8019390032620064b400c948019250032420020e40041880082d00105200209400410800a50 15 32767 7 127 11 2047 23 8388607
def cc_3_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xa72a229859808c68c08c08c08257e24ba4a04244204204203a43a03a03243202e22a22a024324020204e021020001000 0x1c5e0038ba00ad64015a897b24d8c048b17c57800cae8019490032820064ea2409b0008590010a2f0011800c22b4303e003064002d2037822001c6c0038b8006560380aa45d044001ad000759000e3645b15c0e029800650000d2a002a4c8ae48815c49000414000b5c0de0680071740062c801c550018a3164d74015acc4e3550056a31609761f92cc3b2558ac4a21c057800caec5514e0032840064ea2309b00192a86c24c0061740042c8018550010a200607400c0ac4a4540016a911c5500149a000c508a04b913c9403102e001b4489a4711308d00149a001b5089468000ad4000c10002b5088e6811140f0311a24450448a68d11491803322e45145889c8a912d140015ac4493548902c8006562230aa44404c0010800060c000d1a001a48 12 4095 5 31 11 2047 23 8388607
def cc_3_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21a099e19e09c19c09a196296094180a8007c27c07c07447406c46a16a06a064364060248c34a340340077003000000 0x4a42633589066a881c9b0ac12e002a4c9024880064a23f89247e02400546800315001524000a5c35e0486bc5223e1ac47b3548f44d91e49923c12e4772588ec4a8938940004144750240016a91a89500062847015c0032a0694170981a2002a340032711b84d0981a8002b508d46811a00f0d29a24681448e68d11c9180d422e4714588de8a91b5140015ac46c3548d64b11a4952338260008400038b80031600062a001c508be2c80065622a8aa3c106400109117411000e2e800c5a0018ac0071540062a002b490056826149763212a80195a0032b316c55800ca8c5f14600328af0415800c2a80184a00109318c11800420b4403e0030640071b22f8ae3c0054 12 4095 5 31 11 2047 23 8388607
def cc_3_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d2a3018c022c18b02242639968959055c24f2134248151c1440d10043050c04204a1a250c94023088c023001dc070010304000820200002 0xb5b0006b0002c6c0056a0c18d30015a034506c0010c0f08111a381e000b5c26048800ad70015a8002c5e0058ba0031640162a802c520018a2003141831af002b5d93a69c00ad24015a1002b419384bb1dc9663792ac9b25100547b1b08d64d0ae80195989c2aa0065440149ec491359320bc00a1757d82e0008590050aa00a1480042880284a78408c00a0f80141e8028350050644bd1700062c000c542b08a123c9624412a42806800109124c111dc92a3bb46c84e0b1238d62439aa15825c0014b0002950979280008288fc048002d20ee8a215e46c25e8b9244960f012a493044908489244d71319a81df254001468002082479af48e3528f86951acd180052f1b625a2704ac0029480152747724a91a48c00a9089791f26323d88427b0e04d61f89680192991824a0064850481e95c03526405a0020a4ae8128008212768d878093241920000b5c3ba0686d91740062c9384550018a3224d74015acc6f3550056a2780978ac12ec8824e90e4851ec8ea3491b48615d0032b30ec55400ca8c6414d8c028b1044b61b8929be05d0010b255815400428a0802d2b404b2109724111a4801244c84912089112e124480244 14 16383 6 63 11 2047 23 8388607
def cc_3_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc01b6071ca6380c7018e031c062829b5536026c04d80990532026404c809901261a4c04980930126024c0498093012601ad40a570b120e101808006 0x127930c97a6112d4c12569804a400a93a5f9254be2460054840068f800d1e80193a0032732f44d800c98cbd12600324a0060b4004148018250010420064a25c092002b4f00569600ad1c015a1cbb24f9744972e491e5b921802a3f00547600a8dc0151980194f00329600651c00ca180193f0032760064dc00c9980192f00325600649c00c9180084f00109600211c0042180083f0010760020dc0041980082f00105a0020ac0041380082500104600207c0040d8008170010272cc17000c284b12389604680064e25789a00183895c0692d4d3e5a1a5cb234795a6872b093e55925caa2479524872a08fe5391dca623794a46600653c00ca58019470032860064fc00c9d8019370032660064bc00c9580192700324600613c00c258018470030860060fc00c1d8018370030660060bc00c1580182700304600607c00c0d80181700302757517eada2dd54457a9c8a7530d7ea51add48357a8c6a7510d3ea11a5d40347a7c68600697c00d2d801a570034a600693c00d25801a470034860068fc00d1e801a3b0034740068de9a11b001a350032bf4a057800caed1515c0032b600656800cabd091560032ab3c855000ca980195200329e00a53800ca6ced14c00329600652800ca3cdb14600328b31051000ca180194200327f2f04f800c9e80192f00325c0064b400c2f80185b0030ae00614c00c2780184b00308e00610c00c1f80183d0030760060dc00c1a80183300305e0060ac00c1380182300303e00607400c0d80181a0010332d806000c0b80181600302b29005000c098008110058d800b1700062c000c540058a000ad624e9aa00084894008800b5b00163634506c0010c0002d2001636002c5c0056b0c18d517182a4a0044 15 32767 7 127 11 2047 23 8388607
def cc_3_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0dd0ae80e647203901c80e40720390198ccc06603301980b465a02d01680b405612b01580a815402a000540000000000000000 0x3488002932640924ec45e9d68b53a115a732294e535e9c86b5388d5a6f9a9001b4e00369a00a9365f924802a459bc4833248f66e91ccc62359b846200653400ca48019450032820064f400c9c801935003262006134004248018450010820060f400c1c8018350030620060b400c12cd825c9ae4a135857000ca84d505c0030a134c8e26911a0019389a22680060e26801a0019289962493204926d1a7cd934b9a868f33cd0e67127ccd24b99848f32890e6491fcc723b98c46f3148cc00ca780194b00328e00650c00c9f80193b00326e0064cc00c9780192b00324e00648c00c2780184b00308e00610c00c1f80183b00306e0060cc00c1780182d00305600609c00c1280182300303e00606c00c0b801813 13 8191 6 63 11 2047 23 8388607
def cc_3_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0691b481a40d00e803401a00d0068034019827d43e01f00f807c016a0b005412a015008884401828b045802c00c28600300006 0x280a38a008d000d389fe4d000c389fc0d27d9240034a27a124a10d3e83b4ba04d1e7eb439f893e7d24b9f291e7c2439ee8fe7b23b9ea8de79a3300353c00d4b00351c00d430034fc00d3b0034dc00d330034bc00d2b00349c00d2300313c00c4b00311c00c430030fc00c3b0030dc00c330030bc00c2b00309c00c2300307c00c1b00305c00c13005d3c0174b005d1c017439e293e7824b9de91e772430058fc0163b0058dc0163300353c00d4b00351c00d430034fc00d3b0034dc00d330034bc00d2b00349c00d2300313c00c4b00311c00c430030fc00c3b0030dc00c330030bc00c2b00309c00c2300307c00c1b00305c00c13003d12752500035427485c00114000f440058d0015340010e273834003d2000f509b09726b15c9c617000c509c28e2692340034e2689340030e270034 13 8191 6 63 10 1023 22 4194303
def cc_3_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xc206103081840c00e003001800c0038a1b82dc06c0b60188ac406202b19502a0250006883001800c006003001800030000000000 0x51b124a4e69f498d2e921a3d1f343a3c49f47492e8e123d1a243a3247f4608ee8b91bd1623300329e00652c00ca380194300327e0064ec00c9b80193300325e0064ac00c9380192300309e00612c00c2380184300307e0060ec00c1b80183300305e0060ac00c1380182300303e00606c00c0b8018130038a8006d7000e2850625ca082b944417000c2850f238a004680064e27f89a001838a1c0680069500052e4fb1240038bc0071768a1ae802b599d06aa00ad46899a6d12349a2068b434d049c92ecc22592704ab4309467e126d0b2499f248b42890400cae8019590032aa00654400ca680194900328a00650400c2e8008590030aa00214400c2680184900308a0061068312e505250a082b80065428182e001850 13 8191 6 63 11 2047 23 8388607
def cc_3_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xa26d102881440a204f0a7813429a04b09c26dc16e03701a84d40602b001686b405612a0444420010008003041800c00600300006 0x29d122001a38a7e4694585b2798b200295c9b82a800a4f000c9c4de13400326000a0625280a53603c0030614e00b800c1100193ca6c0794f496a9e12b53b24ea744840068f800d1e80195d0032aa00653400ca2d3913e00327b4dc4f25e89700192da6a07c0060c800c0d0018160038a94c417000c28001b54a444694844d000c1c52f0340038a14b417000428000a54a3624800697000e2f001c5da666bb4c8d66981aad2e3519d869a00ad26961a2802b41a3c4bb4ac9668e12ad2a25127249b4a49249c122cc02410032ba00656400caa80195100329a00652400ca28019410030ba00616400c2a80185100309a00212400c22800841a4a0b80061429191c5222340032714844d000c1c520034 13 8191 6 63 11 2047 23 8388607
def cc_3_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1153aa94536a9914c065852449204619f20ee5713359994cbe64f827051ce8c13969c04c105a321610046102e10b605040ce003 0x715000da453316ca262c93b057000cac55e1540032a000a532728a200281896a028006d7000da253216ca242c800a572720aa00294c00329157051000ca00028189680294185126c09a4ea134a082893584d000e28001b509660b80021425982e556054a620994441100141e4e3034ab46d9564d82ac136001a60aae2d80065a2740b2001960a602b9440550014a64e2144aaa0d80061800140c4b2014a1e2a93845100149a002818962029488572800aa00294c9a428800a0625800a52115c9fe2a800a532688a200281895e028006d5000da2002a340052680020e25701a52f05ca1c0a800a1327002200283c95c06954cd22a91a2001a48aa24894b85b2868b200295c9be2a800a53000ca4550144003280006122a782200281895a0280071528f0b64fc164a9a2a93c4532670a24bb0189580293ec5529e922001a38a964694ac5b2858b24f015c99a2a93084f000c9c5291340032612e80625580a001c50a784695245b28e0ae4f91549de2993305125c80c4aa014a362b932c5125c00c001a38a8e4694a85b2850b24ee15c9942a93004f000c9c50c1340032612dc0625480a001b44a764694645b27b8b200295c9922a95145100140c4a80149902880068e2a191a51816c9ec2c800a5726e8aa4bf13c00327000a4d000c9800281894e028006d028b8b64f5164a822b800a532630a200281894c0293d0550014a6002818 13 8191 5 31 11 2047 23 8388607
def cc_3_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd019a03281e500ca01900b1c0e3019c552a1e5404a0194012802500480490012002400480090011a0e300c5027726ee01dc03b807504ea01354004d 0x57e138afa268006042bd8a657a1400032580064b2d41a7da734bb4868f678d0ece927d9c24bb3648f65c90eca91fd9423bb2246f63c8cec68a7d8c14bb1628f62850ec489fd8813bb0c26f6144cc00c9780192b19824e31848ec102780184bafe08e00610ebe01f80183baf206e0060cebc01780182b41604e00608ebb80f80181b00303359c05c00c0980181100169800693000d1e16214cace0981080f000c18574044ae26b800ad42b18ae57005cad88b15ad142b502600093c0014780064f2b99af57235aade6ad5b8d48015a756d34aad268c00ad0800d1f001a3dad027c0064f6b4097001929003244006486b381f00183d08207958c57000ca8002b4f00569600ad1c015a1d6524fac849758891eb0921802a3f00547600a8dc0151980194f00329600651c00ca180193f0032760064dc00c9980192f00325600649c00c9180084f00109600211c0042180083f0010760020dc0041980082f00105600209c0041180081f00103600205c00409e7945fcea8b79bd15f33a29e6535fcb26bd958d6f279ad64b357c6a6ad8c0d4f149a962734f00569d894d2f0c9a5615347bec68d7c4d0c015a15ed25fbd64b779c95ef2929de224fbc049777491eed921801a3f00347c0068f6ea8af80195bb982ae00654ee38a780194bb8028e00650edf89fdbe13e97827b6fc4bedf09700192b00325200648e9a0910019218620be00616de202b80185369009e00612d72023801843b7a07f6bc0fad481ed7603c0030760020e6ba81b8400350030675980c800418d6003043805e0060acb001380182300303e00606c00c0b801813 15 32767 7 127 11 2047 23 8388607
def cc_3_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xaea8a8a8a8a8a87e786a6868685a584a483a3838383838382a2828281a181803 0x168c8e2d111a5a1138b402680060e2cf81a59a14cb322890d44b000c92001818b300280064e2cb09a593458b248a0006062c800a001848b1c08961c13000c20584148b06289604572c00a8001810 8 255 3 7 11 2047 23 8388607
def cc_3_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xa64ce165872c09604b023891c08a14502281140802c001f82ad4540a905480a404c1829010008004002000040000000000000000 0x347c0068f400c9f00193d0012780064b800c96db003ead0064002d3000d26001848084088006102b8122583144b1c0896e8d72dc9a857425cb022b95a88d2be89a5b4458b668a000a932bd8a658704c0030796f0d7add9ad5b8356b6e6a56d8d3ada9a55b2346b626840068f800d1e800a3c00327c0064f400c9e5b003eaee07b6c007800c0cd350120030221401102582e5ac458b568a0114132d71af3c735ab5a6ad0e4d48015a72e634ab5468c00ad0800d1e800a3900346a0028c400c9e80093900326a0024c400c948019218640bc006169e282b00185269209c0061297282300184208406c0060d46301700182a2c204c00608800c0f00181a00302c00604ad312e5a5250 13 8191 6 63 11 2047 23 8388607
def cc_3_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xae536a68494921206404718a4ee9c93906a8d41a0b40644c4535a604c09451918b300600a213122440435006 0xa48b0e05800ad7000dac5c43540036a177cd20015a05de15c0032a16180f0014185dc24ca7426161413001420000a54b08078002942c18165da368bb26c1750d72ec1ac5d23549806a175c962eb12a58203c003060002120280225d335c0056a012c17000428000a5c0014916040b2c001e5d436c9846d1748d92e89b05d0358b9e6a17389b2e6930001920afe0780060c2bf01e000a40afa05972cd60015a8002b4cb94691710d10015a05c9248b90488006482be01e001830b8c8b1715140228260008400014980028e2bd81657a03c0056b92fcd62e21aa002b50b8669000ad02e112e5c1250af20780060c000da6001a3c0032700064c2bb826001840 11 2047 4 15 11 2047 23 8388607
def cc_3_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00b00a65a60a60a60a60a037567407407027006656606416024ca4c04444214203e228b2802232201e208b080023001 0xc008b17fd140005a65fe14cbfa0997e5162fc22804504cc268bd84916b08a2ce10458c188ad82d14b05228e09450c0e69d7c8d370292760424dc0429d804536fe0275fb04dbf409800212422022df7042001082002102faa285f424c0058b97cd152f91265b104c0050800029500052058e02cbe06d17bcd82ea1ae001b58ba46a8006d4000cac5ee154b1a0795940c2f612653d130b180995901000052e000a58ac6041750db000db45d23640036c17a8d62f49a85e816c0032c14f0482c581e562030bcc499628132b0820000a30005041790d60015a8002b4c003691710d1000da0001948bc62894ec482c481e002830bc249962013001420000a4c 12 4095 5 31 11 2047 23 8388607
def cc_3_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x9208e28c18c08a15b85624e44a234b3402e32e02832802802802801c61c01061001000c20c0063060060003000000000 0x828c3c04974cd7000c9062445ec428a5790d36ef9a2e1f25ec3a4b587095b0d9295c4246c0e48a00a8f800d1d001a3600546572c536e18a2cbf12d00325372849400c90ae602d00105386809400410db403cad8061820d62fa9a85b303cad606000292000d20618568c2eac000ad73039a45f3340b844b97785730b02e001850b640795a40c2e2a2e000848c28089714d730002e5f9050b8c8b974cd730792e60e15cc1a0b80021430422e5c635cc0c4b980c572ff82e5f8050c108a000293303228000a4cbfc09980d140005a65fd04c 12 4095 5 31 11 2047 23 8388607
def cc_3_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40b40b40ac4ac0ac0ac0ac0a447967807807427406a56a06816616606036003182c21a91810e50c10c00c0082080004 0x62e63e25cc7a4a18f05731c1ae002b50c6e2b812c1732522f63145dc926bd920d77239ae002b59c186ab914d48015a8802b50c864bd908977200af63f15dc760bd8e81771c82e0008590940ab8d814800428800850c688a18cc97316a36632464c624996dc132b70205c52440014a971514316026000840c5e8b38b9146f79aede9355ba84bd8b49740152761b24ac5648c00a908db11f001a3a00346c6d48caec8aedcf15598025a0064a6e889280192187205a0020a7150128008210034700028c3131ac002b50b88689720912f18a2001848c500896d80f0014185f4244c4c8b981d150015265b504cada08174c913119a262214400549000652000424620044 12 4095 5 31 11 2047 23 8388607
def cc_3_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60b60b03b00b008d28a18a08057e17e07e07a27817804984423c438222b1e21831801801800c60c0063060060003000 0x2d332f09a65d034cae8bd8b5177099a6802b49cc868a00ad0731923662245cc228d98051427826e5f04a0010920021232e02365b045cb40880021071992a65846cc948c995c932dd826572040b8c489950d13298a25c6458caa8b3949146f81aedea355ba44ad9289540152761d24aca248c00a908da91f001a3a00346c6d88caed0aedd015598425a0064a6ec09280192178e05a0020a728012800821b740795c40c3231ac634350b7207800a0c00052c001a50c9c8d9935182ea1b664a358c646a17389b2f40b664c06c0030c16e00f2b78186464500014b800ad731f02e638050c8c8b974cd732212e64115cc7a0b800a140005ae644250c780b800317320928637050 12 4095 5 31 11 2047 23 8388607
def cc_3_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xa530b52d6802d0057069e213c027804c068821100210240048000f811b0832086400b821602270a441480108100e040a241400182030002080400001 0x5d435ec626b5748d5b2b9a9002b4ebe4695710d18015a1001a3e00347b2f44f800c9ecbd12e00325200648800c90d6703e00307a1040f00041c8018350030640020c4004186aa45fd508b7a8d15f4ea29e9b35fd346b7a60d5f4b9a9e9534fd28697a48d1f489a1801a5f0034b600695c00d29801a4f00349600691c00d21801a3fd1e47c0068f400d1b801a350034660068c800cafe8b15e0032b600656800cabe871560032a600654800ca780294e00329600652800ca3e7f14600328600650800c9be7e13600326a0064bc00c9700192d0030be00616c00c2b80185300309e00612c00c2380184300307e0060f400c1d80183700306a0060cc00c1780182b00304e00608c00c0f80181d00303600206400c0b801815003026002046e99a667b04c00108184cd733e1ac67a354c366a1890d20015a05a803c005061718d633b81e000830caa6d18bcd80015a6678348cec68800ad02d381e0028300010b19d0152d2816000820ce24b1694943399b661d368c186c99c8d8338036001860b4807800a0c001518001920b46058002082e29a8002b40cda0780020c2d081e002830ca84b188c92000d185a002c00504194c96311124002a30b3e05800a082d191c002a30ca46d18b8d83109ac002b500056999b8d23361a2002b40cd64919a891000ca46691440030919a0112cf01e0028300034900029032c1b462d360ba46a9758952f70aa001858ccc0a96f00f2b9818000b5ccbc068002d332e81a050044 15 32767 7 127 11 2047 23 8388607
def cc_3_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x8703ea9f40ea8740ba01b10d616b031a1882c405a42c85640a4752028854407383901c80e0241820010008003a31b10d8068201a 0x1a88d23509a2001a48d4048800a53000ca469f1440032800061234f022001a58d384a9a345b3448b25d415c0032b190855000ca85e6134d324d8006983310b6001968ba42c8006583460ae688154bd82680069234b12200295cd022a800a53000ca46041440032817704d34992e001a500052b8006562e20aa001950005299a00512f089a001a3e00347b2f44d800c9ae9012600324b4dc4900062a001c5e0038bba18d34015a4e8e345005683a349774612add424d36c493988914da9208019590032a200653400ca480194500328200617400c2a80184d00109200611400420800c500038bc007177451ae802b59d066aa00ad472112e9b6259ba44aa6d494744926e882450032ba00656400caa80195100329200650400c2e8008590030aa00214400c26801845c1e4b9a1017000428002a38005268002d034322f68545ad068ada0914800da7001b4dc0849a00a926e2122802a41d0247ba008d400ca680194900328a00650400c9c80193100309a00212400c228008410030720060c400c16801825 13 8191 5 31 11 2047 23 8388607
def cc_3_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b033602680c908910322024404488890110061c0bf88790cea11d403a807500ba605248a001008200030205810b0016002c00188030004040800002 0x14680031435f9b66be360cc04d93089a2e91324c0260d7a4b9af09500051a6ba348d7268800a9735c12a002a4c97e49180491001520000a34001681ad8d735a9a8002a5c97e4b171095001528002a4cd68488006d3000d26000a3c4182480060e02901a001a4c0014781480b000c1044025ed604b4f3095b57929002a4ed5c494ba091801521001a3e0014740028d800d190019390032620064b40049480192500124286c0f800c1905202e00305a00606800c0b72245fe3e8b7c6915f89a29f1235fe226b7c40d5f879a9f0e34fe1a697c30d1f859a1f0a25fe0a4bdc0896f7d92d6fa257de64adbbc94f729296e424f00549db8492f6a9256d4247d9248db1490c01521001a3f00347c0068f7600af80195bd762ae00654f5b8a780194bd6628e00650c00c9de8f13a0032736fc4dedf09b0019330032636fc49edf09367e12587a0be00616de482b80185369a09e00612d7382380184343a07e0060ecb181b801833d6405e1440b400c15800829d6204fab409400c1180082100303e00606c00c0b801813d0c2b8006563558aa001950005298006523548a2001940c1e2a9a9cdb3531b06a516c0032d1a0c59000cb06a406c0030c000a4f00151c002934 15 32767 7 127 11 2047 23 8388607
def cc_3_54 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409408e38e08e08a28a08628606706036006006005a35625415215205014e12362202011e1145121120101100008000 0x27511e000828dba0480028d36c09a6d813c001259b80d376f9a2ede25edb84b5b6c95b6d1294be246d9c48b3788fb6c91eed7126b9424a1540b400414ed602500104200a973671246c7240c1c2b9b4417000428002a34003270002930005266cc24c003291b4d17b6922d6d0456d9e8a5b38d3a5f9a6802a4d00349200a91400d20ecd239d9646380453400ca4dc4145003283ae04f75a09aeca04d001092ba011400420ec824c00125000ad73639aa6ba24c97e479b184900051a000c54d886b1b0cd53611366c1264ba84b93089631f92a4c0250 12 4095 5 31 11 2047 23 8388607
def cc_3_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xae1ac1ac08d08638418408218208018005565405215014654414404214014003c23c03823801901231010e1045021001 0x14680024b3809aef003559824adbe4954015276dc24adfe48c00a90a8611f6fe23ddfa24d7604942d016800829df804a002086619366f9258de24a00029700052e6f625cdf28bd3091777c1ae802b59da06aa00ad449c92e801a592704aa0069477b924ef5241c7e2ba006566e90aa801951d8229baf05177a02e8008597980aa0021477912e000928dd66d9bc4d93621264c223cde02480069537692e000a54001469ba04937409e00092cddc6bbbb0d566192f6eb25d00549db6892b75123002a42a5247dba48f7738935d11250ac05a0020a773012800821dc64b000a9425f1226c8244001251b8cd73671aa6b524c005479b8849366122001a4c 12 4095 5 31 11 2047 23 8388607
def cc_3_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0ce0cc1cc0bc8ba1ba0ba0b62b41b40a0a9a38a88437486e35e85834884234204013e13e01361010e1045021001000 0x18385538f1366dc268da04c9c749838e0b6001960e360d800618000d1a002a3400327000a4f38c9a4718344005499c5c9238b122002a40003291c5451000c24714044e024d1bb8982a492a70836cdee6c93008f000d1c001a349844600064a38189254d26ce004b1bb0943839b66f53649844780068e000d1a4c0230003251bc04937012c002a50a8248800ad73669aa002a3c0034700068d25f918001928dc42495149736f924002a400056b9b2cd525f91e001a3800346800a8c000c946c6124e084d1bac9826092a6ed2540014a930117b75a2eed334d005693c24d14015a0f08259e0e4a24e493400d24938245003483b085775e8aadd414d00329398051400ca0c4004d001093c1811400420ef2254001251c10db37c9b26be24c980479c0c4937b12a001a5c 12 4095 5 31 11 2047 23 8388607
def cc_3_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80390031c0e380ad355a02b00d600ab031e72380c7008d031a0234046807334e601cc039806f08dc05b803681513811242000400040808001000004 0x1c540034b800717800e2e802b590056a200ad34015a4802b45005683cf89779e92af2d24de78493cec917979208019590032a200653400ca480194500328200617400c2a80184d00109200611400420801a540038a000717800e2e802b5d0056b200ad54015a8802b49005683ce49779892cf2a255e704a3cdc9379b12280195d0032b200655400ca88019490032820064e80149b00185d0010b20061540042880184d00308a0068d000d2473435ae666ac00ad38015a173225ee624b5cc095b97929002a4e00549400a91801521001a3e00347a0064e400c9880192d00325200649400c9080183d00306a0060b40041480182500104200ad4000ca872b05c0010a00068d000d2872d35ee586b5ca8d5b949a9002b4e00569400ad18015a172825ae4e4ac00a93801521001a3e00347a00653400ca280193d0032720064d400c988019290032420060f40041c8018350010620060b400c12802c5f0058b600b15c01629f4735fe8a6b7d04d5f9f9a9802b4f00569600ad1c015a1801a5f0034b600695c00d29801a4f00349a00692c00d25001a4700548c00691400d1f801a3b00346e0068cc00caff3a15e0032b600656800cabf351560032a600654800ca780294e00329a0064ff9709f00193b0032740064df9309b0019330032640064bc00c9700192d0030be00616c00c2b80185300309e00612c00c2380184300307e0060ec00c1b80183300305e0060ac00c1380182300303e00607400c0d80081900302e00605400c09800811da64b9c909639192a6da250005499c8492390122002a40 15 32767 7 127 11 2047 23 8388607
def cc_3_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xc30184070806100c20184030806002c0017e06fc05f01bc05426e604cc0097032e02580b9246d0a39447000b06160020184000800100008301000004 0x75e25c758350753124754144754230755350753144001c5e001c5d76035e002b59761352002b51002b5076034e75f34975d34275c34175b25e002a5975a252002a51001a3e001a3d75914d75714575612d75212500085900085144804d3d0045001829001821000c5c000b48001b4400094800294400185805d05400183800281806205c04504c74f45e3d745a74e45644b452001b4d000b4a000b49001b46001b45001b44000b4117624d74d24974c24522324100194d00094a00094900294600194500294400094144405e00185205d04600184500183a00083900283600083121f02e00182200181a000819001816000811000c5c001b5c00295c05d04c00184080045f7f845e7f545b7f145a7ed4577d44567ce4537c84527c435f002b5b7bd357002b53001b4f001b4e001b4d7b925f7b325b7b02577a72537a624f79e24d79c24b6d52497982475f6245793243789241002a3f78623d78123b77d237774235002a3376f15f00195b76815a76215775115600195300294f00294e00294d00293f00293e00193b0019390019330029320019316b312f00192b5c012700192344305f00185b3cf05700185375004f74b04d00184b00084974a04705c04500184300084100283f00183b00183900283700183300183121e02f00182b16f02700182300181f00181b00281900181700181300281173e16c73716472d15c00195874815400195073414c72814473113c00193874613400193074446c002c6074326c001a6074216c00196872a16400196073d15c73615473313c72713472f13c001938740134001930 15 32767 7 127 11 2047 24 16777215
def cc_3_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xb219ea9e09e09a29a09a098198098063b6205e25e05a24894614414404404214202302201a418118016102a020001000 0x5a44bf45c0038b171115000e2878024cefe48000a8f3bf0ae001950005279dec943a98a26cc24cdbe69c006d26631a1001b41003681df096bbd12b002a4e00549bde48fb6f91cf78232eee463dac56ba90ab77614e003293dd450800ca080293e00527a00212400420a2702d2e004a00a06401408f714540016a8002d43b89a0773468ee48c1d9d1700162c7664540058a000ad63b81aa76a154ebc28800a4d0015a876e45eeda8a4006d3800da6f6c23ded646bda855800caaf6914e00329a00a4f800c9900183900306200206400408e0f25c9d44a018817000428000b5c001691d9d1b0016347664640058c1d95163b222876336c0056c000656000c9c002b5c 12 4095 5 31 11 2047 23 8388607
def cc_3_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7ac41ba5ba0b62b22a09a00a00a009a38e68e08e08a28a08818618607e47e041f4003e11f01e01a2181142029001000 0x7a535ef486b5e8cd5bd11a9002b4e003694006d18015a17a125ef404a5e1492bc0123605236b8846a00a4f400c9c802935003263ad84b6e109297603d001073e7c0d400418a2902d2e604be588d3ce9ae6d9350b884a9ad0913c109260625cf2e4a17f84f3ca89879b568f34ac12fd172e19ae60524cf28481df8573cc82e001850f2e8a1e58933ca8266d9358f286a9de0d130212e002a4c0034893a88d3c889a001a449d44a000691001492000828f18049e48d7bc81a978734df08695dfcd1bbb9a2f8f25ef1c4b5e3495bc5929002a4ef0e49a00692800d234c524500348800a90a5f91f6d923dd6a27b7044d40149680192900524a0064851401e97203544605a0020a7c5012800821003489e20d38015a6ee0249f0e48200a8dbc191af6c15aeac2ac00a538014a68019390032620020e4004188028190050220028d36c09a001b40db0480002503c29ae7843500034b92fc962e212a001a50f064880064a3c1092000a4c 12 4095 5 31 11 2047 23 8388607
def cc_3_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x904fa9f03d1782ce590b20640c4580a794e0948fb1f03a4740e81943205c8a909c06c0c01802102200400000 0x3e01a47bf340ece8d80071a3b3232001c60f868b1f09143e08b6001960f7c0d80061830792e002b40c268b9ef1163dda2a7a2450f42499e48903ac8b2001958f742a9718912e322c001b40f70ad1edd583be1a27b625cdb84b1ed4953c7128002a4cf68489dec913ac0aa7b246cf488d1831193d8a3077a234eae2a9ea8952e29225c54509d4481eb0130004207aa350003681e44900014a07af568f5cac1e80d73c81a87ad25cdb44b1eac953c5928002a4cf524880064a3d40924de35c00369000ad03ce92c605254ef248983c9700149a60f244 11 2047 4 15 11 2047 23 8388607
def cc_3_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ae0ae0ae0a45a40a40a40a409e37367207207206c36c06065c25c05a15a05a01df1c01a1181088042021001000000 0x3173ef1ae7dd25cfb82b9f6c543eb92e7d62500c40b9fb117be7a2efeb35efd46bbfa497bf412efe725cdb84b3830957f21297e3251fc44a1f8057bef8aefda05efb20bbf601700042c861055faa0a4002144004287d335cfa44a1f44173e6ab67d0564f9e6b9d7059000c9c002934ee28a8002d52e29a87c645df848abd9cd7be69ae802b4e003694006d18015a17b7259f5c4a3e888f7e611cfcb235f16463dc8577b68ad75d156ec82aa00a4f7b689d001939f9426c00a4d40149a0019318a40baf501562581e800839f9206a0020c4005aa000b40f8e8d1f19183b3a2e001c58ecc8a800714000cac7c51540016b9f00173df82e000b58 12 4095 5 31 11 2047 23 8388607
def cc_3_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40a40a40a21a20a208308017e17267207017003da3c03823422291c3163160103100100100100046040040040002000 0x5a67f645ef9a8bbffcd1bff1a2e1324dffa493ff09176d120f6e15aec02adfec51bfd0a286604d001093fe411400420fd3354005269fdd5b3f62b27f635cebe2c800a4f000c985c6358f8e8bbf0d157b31ab7ec35500569c006d2800da3002b42f704b3ebc947d211eff4239fe646be388c7b98aef6515500527a0064e40149a8019318a60baf54155eb81e800839fe406a0020c7f322c7d2450fbc691f44d03b3a367ec458fa08a1d8cdb3f81367ef260f822d9fb81b000c30000b5cfcc4a1f78170005ae7e5250fba0b93a9173ee02e7d7050fcc8b9f94d730792e7e115cfb60b9f581400062e7e1150 12 4095 5 31 11 2047 23 8388607
def cc_3_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xe501c8079007181c43f88031006102c20182070406001a6351472240c480890112022404401722ce401bc1b7806e02dc01b80360254300f340828002 0x1a5c001b5c001c5e001c5d82235d82035576734d002b497fe345002b4181f25d81e25580824d81d24981c24580b24100195a00195981b15600195100194d00194a00194900194881b14600194500194100185d00185500184d000849001845000841000c5081805c001a54001c50001c5e001c5d7ea35d002b59766355002b5181934d81734581625d80d25980625581525181424d81324500195d00195900195500195100194900194100185d00085900185500085100184d00184576745e7cf45a7664567f6452001b4e001b4d60424d4bf2495c42454de241002a3d78323500195a76a15600294e00194d00293e00193900193200193100184d000849001845000841001839001831001819001811000a3400192881034a80f34680e25e80d25a80c25680b252002a4e4bf24a4be246002a42001a3e001a3d00193900193100192d00192900192500192100182d0008290018250008210019480008488090445d335c000a4000194080835e80735a806356805352002b4e5f234a5c4346002b4280424a803246001a3e001a3d00194d00194500193d00193900193500193100192900192100183d00083900183500083183945f002c5b836457002c5383335f83135b82e35782b353002b4f82934b827347002b43001a5f001a5b001a5a001a57823256001a53001a4f002a4e001a4d001a47001a45001a43001a42001a3f001a3b001a37001a3300195f81a15e00195b00195a00195781215600195300195200194781114600194500193f80a13e00193b00193a00193780213600193300193200192f00192e00192d00185f00185b00185700185300184f00184b00184700184300183f00183b00183700183300182f00182b00182900182700182300182100181f00181d00181b0008190018170018150018130008117f74687cd4607664547703547c5154000b5c77134c 15 32767 7 127 11 2047 24 16777215
def cc_3_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf015a0a904abcd57009e213c02603411682010401c0938006810cc099802a125400a801206240038207000989130026004c00190020204000408001 0xc50002b4083f46c002c607fa36c002b68766364002b6083e35c83d35476a134002c5f002c5b002c57002c53002b5f86635e002b5b002b5a002b57863356002b53002b52001b4f001b4e001b4d86125f85e25b85b257858253002a4f002a4d002a4b002a47854245002a43002a3f002a3d002a3b84b239002a37844235002a33002a3184015f00195b83c15700195300194b00294a0019490029470029460019430019410029370029368111356b712f00192b5c712700192300285f00185b00285700185300284f00184b00184900284700184300184100283f00283d00183b00083900283700283500183300083100282f00182b00282700182300181f00181b001817001813001a5883a25482216c81916476715c0019587ea154001950002b4082104c818044002c5083826c001a607fe16c00196876616400196082015c81715483706c001860826264001a5883525481f16c81416480815c00195883415400195080d13c0019388321340019305d314483046c002c6082525482f16c00196880616400196081e15c813154001a3882d23480b13c00193882c134001930001a3882a23481014c8041444bf13c0019385f213400193082825c001a504be15c0019585c415400195078314480f13c803134001c5e001c5d002b59002b5182624d82524582415e00195d81b14e00194276a13600193500085900085100184d001845000c5482105c001c54 15 32767 7 127 11 2047 24 16777215
def cc_3_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xd89d80d61c49c40c40b86b80b80b809909619609419408e38e08c18a14df4c04c04a148148046113a120101100008000 0x856354853348846344002a5c860254002a4c84f24885f244002a4060e25485d36c002b68848364002b6085524485223884523485c16c001960002a5c85a254002a4c84d248859244002a4085734e002b4d85625a855256002a4e002a4d84c239002a3100194900194100293678313500084900084100282d002825002a34002a48001a4c000828850024001a4c001a4c85335a852356002b4e002b4d84c345002b4285125e84f25a84e25684d252001a4e002a4d001a4c002a4a002a4684c245001a42002a3e002a3d6ba13d5c91354bf12d0019295ca12500192100283d00283500282d00082900282500082160e15c002a34002b5084a45e84945a848456847452002b4d001b49002b45001b4184625a845256002a4e002a4d002a3e002a3260114d0019495c41450019416b912d5c812500284d00084900284500084100282d002825000c54002c5884345484236c84136476735c002b587df354002b50 12 4095 5 31 11 2047 24 16777215
def cc_3_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xd901b0076006b81d7017672ec05d01b9037202e405c809f353e027c04d84990532026404b827b386524c8019001c2c38007000218040000100000000 0x1a44001b4076745e002c5a002c567f645288135e87f352001b4e001b4d87e24d87424986f24587d24187c23d87b23500195a87a15600194d00194900194500194100193900193100184d000849001845000841001839001831000a34001a3487835e87735287634a8753464c325e1b625a1382564c0252002a4e87424a873246002a42001a3e001a3d00193900193100192d00192900192500192100183900183100182d0008290018250008215c545000194087004c000840000a48001948001a400019405d435e1b635a138356657352002b4e87134a86f346002b4286e25e86d25286c24a86b246001a3e001a3d00195d00195500193d00193900193500193100192900192100183d0008390018350008310018290018218a745f8a545b8a245789c45389a35f89835b89635789435389234f89034b88b347889343001a5f001a5d001a5b001a5a001a57886256001a55001a4f001a4b001a47001a43001a3f001a3b001a37001a3300195f88215e00195d00194f00294e00194b00194a00194787914600194300194200193f87213e00193b00193a00193786a13600193300193200192f00192e00192d00185f00185b00185700185300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181d00181b000819001817001815001813000811002c5e002c5d002b59002b51002b4d001b49002b45001b4184a24d86824986724584d24184215d83e15576714d0019497fa14500194100284d000849002845000841002c5e002c5d002b5d001b59002b55001b51002b49002b4186525d84f2598482558642517df15d00195976615500195184114d83d14500293a00293600285d00085900285500085184a35c002b58862354002b50 15 32767 7 127 11 2047 24 16777215
def cc_3_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0ca0b0db009e99e09c19c09829808888807c67c07067006e16e06e056c5604e44e04e03c93a13a0381098061060003 0x8a15648a034889f344001a4889e24400295c87f15400294c0019487f614400194000184889d044001a5889b25488516c5d415c0019584c315400195087813c86e13489913489716c88415c001a3889523487714c86d1444c013c00193865713400193000295c87c15400294c00194889314400194087614c86c14487413c0019388911340019305c514488f56888e56088d25c001a5088c15c00195886f15400195000294c87b14487513c86b13400293c00193888a134001930001c5e001c5d88815e00195d88715c88314e00194d00193a87a136001c54000b5c001c5e001c5d76734d002b497fe345002b4188525d8842555d424d5292496622454c024100195a00195988315600195188314600194500185d00185500184d000849001845000841000b48880234001938001838 12 4095 5 31 11 2047 24 16777215
def cc_3_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xac015802ac0d580ab014e129c05282a40330325024a00940128021c6c0867f04fe01f80b21a5f0a213c3c0838807000c041800300020804000800002 0x4ea234002b504ea2508ba05c000850001c50002b400029508be46c002c608bd36c8bc3608bb26c002a688b9264002a608b825c8b72540019288b6124001d6c001c5c001958001950001c5e001c5d001b5e001b5d000b5c001b4e001b4d76023d8b32358b214d8b114545f04d3dc045000d6c001c5c001c500018680680643da044000c5006205c04b05c001c5d000c59001c55000c512eb35d002b598ae355002b5117d25d8ad2598ac25523025100195d00095900195500095106805600185500184a3df04637c03e00183222b02e00182200181a001816000d6c001c6c3e016c06805c001850001c5f001c5e001c5d91e35f91a35d91835b002b599143577d435590f353002b5190d34f90a34b9053479003438ff25f8fc25d8fa25b6fb2598f62576352558f12538ee2518ec24f8e724d8e224b8de2478d62458d32438cd23f8c523b8bf2378b52338b415f8b015e88215d8b414f8b014e00194b00194900194388614200194183c13f00193b82313a7621377511360019336bb12f00192b5cc1270019238af05f8ab05d00185b0008598aa05706705500185300085146104f45e04d00184b3de0473d904500184337b03f00183b2e903700183322a02f00182b17702700182300181f00181b00181700181375e14c001a588a825476715c00195800295400195000294c8811448a61448a14508a416c8a306c00186000294c880144 15 32767 7 127 11 2047 24 16777215
def cc_3_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xf95f03e07c0f43e83d07a09af3026048290118620c40842c2570ae05c0b0550aa05025a4b016024440461006 0x4c256c001d685d2564001d608e125c8e02508dd24c8df16c0019608b114c6f625c70045e001c594f9452001c51001c508dd25e8d425d8dc24e7002498db2428da2418cb23a8c02368d915e0019598d81520019518b114e88414d82513a7571368d705d17a0558d526c8d425c60f25c60f244002a508d236c002b688d1364002b608d026c8cf2607561440019388ce1345d32445d335c001a54001c508cc46c002c608cb3548ca26c6dc2688c92648c82608c725c8c62548c12547551447541348c13407531248c446c8c346860c4648c24608c0254752134 11 2047 5 31 11 2047 24 16777215
def cc_3_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1ec0b9ab61ac5ac0a82a429299209209208c38067e17e041f4003a33a03a03813801ce1c01a1181161049021020001 0x60f25c1b545e001c5a001c561394528c434d002b498fe345002b418e625a8e12566432465d22458d023e8bd2325d414d0019496601450019416bf12d5ce12517d04d0008498fd04500084123402d1790258f42448fb36c6fe3605d22646bc2548e312464425c8f525063c14c8f31404c256c5d046c8f936c8f836064325c8f22508df16c8f706c0018608f53508f425c8f305c6fe3688f23648db35464226c8d425c001a544ea2408e935d8e535a8e03568da3558cf34e8bc34213925e8e925d001a5a001a564f8255001a541b5252002a4e8c824a8f0246002a424c223e6fe23d6be13d5cd1354c012d0019295d112500192123303d17803523002d0008298ef0250008218ed46c8dd2548b215c001a548eb45e8ea45d7012598e92518dd2468e42458b215e88515d00194900194182613a75913617b04d8e8045000a34001c500009508e636c8e5360001a6c4c22685d2264001a608e42540019288e3124000b5c000c58 12 4095 5 31 11 2047 24 16777215
def cc_3_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xc46c40c21c018da8a18058007c27826696606606606035465214c34c04a13a83623413403021ca1a11a01a01a00c7006 0x2c6c9193687eb36476014c00194075b1345d334c001940002c5e001c5a001c56002c5290c35a9093567eb3467663458c424d91d24991c2458c82418cc2398be23176714d0019497fa14500194183f13d7631352eb04d00084991b04500084137e03d2ea03591334491946c002c6076636483d35490b1347e535c9123507dd24c911240002d6c76546c7eb35c91035091726c91626090816c91506c00186091335c91225091105c002c689104647ea36c75a14400193876113400293490e46c76014c001940000a5090c46c002c60001b6c002b68766364001b6000193890b134000b5c90705c000c5890724c002a40002d6c001d68766564001d6090935c002b5090816c00196090606c00186000194090436c90323890223400193876113400183890103450c46c001c588d44508fb2686432648dc254 12 4095 5 31 11 2047 24 16777215
def cc_3_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xd113a2033426601cc0198030c4e180c3017a1af405e80b413346a6804c0298012e065c04b017c34f605ec03d807b00ca5994032016400c6052cc004b 0x76c254001a4894024400295c92c15400294c00194893f14400194092713c00193893d1340019305c614493b56893a56076b24493915c00195892315400195000294c92b144001a3893723400293c001938936134001930001c5e001c5d76e34d934345883156001955933146001945887144001c5e001c5d7ea35d002b59766355002b5164225d4c22595d225550c2518d424d8e424588315e00195d88314e00194900194200194100193a76a13600185d00085900185500085100184d001845000b50001850001a44001b40002c5e7cf45a766456002c5293035a92f356001b4e001b4d92e24d92724992324592d24192c23d92b23500194d00194900194500194100193900193100184d000849001845000841001839001831000a3492935a92835613925e4c225a4c12561b5252002a4e92724a926246002a42001a3e001a3d00193900193100192d00192900192500192100182d0008290018250008215c6458000a5013935e63135a5d23561b5352002b4e92434a923346002b4292225a921256001a3e001a3d00195d00195500193d00193900193500193100192900192100183d00083900183500083195245f95045b94d45794745394635f94435b94235794135393e34f93c34b938347935343001a5f93225e001a5d001a57001a55001a53001a52001a4f001a4b001a4a001a47768246001a43001a3f001a3b001a37001a3300195793115600195500194f00294e00194b00194a00194792a14600194300194200193f92513e00193b00193a00193792013600193300193200192f00192e00192d00185f00185b00185700185300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181d00181b000819001817001815001813000811 15 32767 7 127 11 2047 24 16777215
def cc_3_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xac035802b005600a60d42166c34d0199033201fcd194d2f065e009c413802700382c7000e001c0038007000a08120424002840500011200040000000 0x1c5495e26c95d26495c25c002a5895b254002a50001c6c000c5c45514400185806e054001d6c001d64000c5c46306c06e04c001840000c54050044001c5e000c5a000c56001c5295734d002b492ee345002b4195624d23824918124595524100194d00094900194500094145d05e00185206e04e00184d00183a2ed03623602e00182200181a001816001c5f001c5e001c5d9b535f9b435b9b23579ae3539ac34f7f834d9aa34b002b499a93479a334599b343002b4199a25f99625d99525b99425798f25598e25398b24f65924d98724b98024997e2479792459752436e524197223f96723b95f23795a23300195b93215a0019598b41578b01560019530019518b41478b014693114584013f00193b76f1370019336c012f00192b5d512700192346505f46205d00185b3e30573e105500185395904f06d04d00184b00084995804795404500184300084137f03f00183b2ec03700183323502f00182b17e02700182300181f00181b00181700181376e25c001a50904154001a4895124400295c93015400294c0019487cf14400194094c45094f26c001a6000296c00196876616400196000294c92f14494e06c00186094c56494b34894a344001a4894924490e1440018489480448d41648d5154001a3894523492914c9221444c213c00193863113400193094326c001a604c116c0019685d21640019608e415492813c9211348ed134 15 32767 7 127 11 2047 24 16777215
def cc_3_75 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a68a088188088055a5405214e24454404403c43c03a13a03813803803233202c32c01a91a0181161160160141121009 0x1d6888456452946c97f25c66324c977240000b5c1b645d001c59138455001c5197d35d002b59965355002b5166325e5d425d97c24e97b24296f23a96123663f15d0019595d21550019516c312d5d612597a05d00085918105500085123b02d17f02597825c6e82480009486e93589773546c226c5d425c97612497435c002b58973354002b50002a34001c54002a4800084896c044001a5c00082896a02497136497035896f35496e26c96d26496b25c9692589682546da25060e15c002a34002b5060e34461345c96645896545496445096326496225896125496014c001940 12 4095 5 31 11 2047 24 16777215
def cc_3_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xf20ee2ee0dc9c8ac80c80c80a339e29839809809809807ce6a96816425675605605224664604414023e13e03e001f000 0x99e344000a48002c589a145484236c76735c9a023899f23499d13400183899c0344c045c001c58001c545d445099126498625897c2548b216400194898d1446ee45d001c5a001c5651e455001c5498a25a98525997f2566ee2519912468842458b21568d415599914a00194999814600194118504d99704588426489725489946c99125c8b115499345e99245d99125e88525d9832496ec24197123a9632360019590019518b11468e414599005d18405598435897b35488526c5d425c001a58001a544c0250001928976124000b4898914865e1445d946c4c045c98825866325498d14400184898c04497824498904498a36c98835c6e9350001a6c8842646622546ed254000a346e8124001a5c98635e98535d98335598435297034a962346001a5e51d25d001a5c1b625a138256983255001a52002a4e96924a982246002a424c023e6e923d6c413d5d71354c212d0019295d812500192123c03d18003523802d000829981025000821 12 4095 5 31 11 2047 24 16777215
def cc_3_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3018603080d518aa015402a40c69c44927820ec09d8038067000e001c002c185604943120121063a107008d811b0036006808118020000080000000 0xa4c9c235a9c1356002b4e002b4d9bc345002b429c025e9bf25a9be2569bd252002a469bc245002a3e002a3d4bf12d0019295ca12500192100283d00283500282d000829002825000821002924002b4d9ba34595c25e9b925a8b92569b8252002a4e001a4a001a46002a424bf23e001a3a001a364de23293715a8b615600294e0029426c613e53f13200292e00292d00282d000829002825000821002819002811002c5f002c5b002c57002c539d635f9d435b9d23579d0353002b4f002b4d002b4b002b4a002b47002b469cd345002a5f9c825e002a5b002a5a002a579c3256002a53002a52002a4f002a4e002a4d002a3f9bb23e002a3d95a15f93515b8b515788915300294f00294b00294700294370b13f69113b5db13753e13300292f00292d00292b0019290029279b712500292300192100285f00285b00285700285300284f00284b00284700284300283f00283b00283700283300282f00282d00282b00082900282700282500282300082100281f00281b002817002813002c5c001c58001c54767450002b589a83540019489ad1448a43548a646c9b306c001860002c589a745476735c001b58001b54002b509b12389b023400193899d1340018389af034000b4877246c002c5c9ab3587ff3547601549ad1449a23449ab45c002c507fe354002c6c7ff34c9a13408b3144000b5c99e134001958002c5d001c59002c55001c517ff35e76735d9a834e9a73429a625d9692599652559a52517df15d00195976615500195193414a8b314684313d7701359a405d0008592ee0550008519a235c99e134 15 32767 7 127 11 2047 24 16777215
def cc_3_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb0d9603280e402ae3552156a7ad005902b201404a8004e049c01184230046007a24f401e013c00780088d110020044000800021c030206000808002 0xc5c002a4c002a400028581a00541870241a505c000a4004504c9dd45e3ee45a9dc45646d452002b4d000b49002b45000b41002a4d000a49002a45000a4107614d0019499db14500194146705e0028521a004600284500283a00283600282a18d02611701e002812000c5c18e35c002a5c1a004c002840a5645fa4f45ea4c45ba4945aa45457a2f456a29453a24452a1e35f002b5ba15357002b539f334f9ef34e9bb34da1125fa0f25ba0825aa022579f72569f4253002a4f002a4e002a4d002a3f002a3e9f323b9ef239002a33002a329cd23195f15f93815b8bf15788b1539ee14f9ea14d9e814b0019499e41475f61459df14300194100293f85413d82713b77d13777413500293370c12f69212b5dd12754012346605f00285b3ea0570028539de04f9da04d00284b0008499d904719f04500284300084100283f00283b00283700283329502f29302d00282b18c02718602500282311601f00281b0740170028139d7254002b5c9d53549cc26c9c62649c224c9bf23c002a389ca234002a309d326c9c123c002b5c9d13549cb26c9c52649bd23c002a389c7234002a30002b4e002b4d9cf24e002a4d9ce24c9bc23e002a3d00292d9ba125000a54002c5e002c5d002b59002b51002b4d002b49002b45002b419cc2599cb25113924d9ca2491382459bd24195e15d8b815595c14d0019499c914500194100285900285100284d000849002845000841000a5c002a4c002c5e002c5d002b5d002b59002b55002b51002b49002b4113925d9bf2591382559c72519c62499c5241002a3a002a369c415d0019598b915500195195d14d8b714500285d000859002855000851002849002841002a34002a480008281af024 15 32767 7 127 11 2047 24 16777215
def cc_3_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20d20d01d00d00d00d00a37a20a209e29649609609607cd7067006e16c139a3612c52c02822421291201201200c3006 0x9fd25ca0145e9f545d9ff35e002b59a00352002b51002b509ff34e9fe3499fc3429fb3419fa25e002a599f9252002a519f123e9c123d96314d8c014585512d77a1259f805d1890559f625c9f523c002b5c002b4c002b40002a3c9f235a9f1356002b4e002b4d002a4e002a4d000a4c002a3e002a3d6df12d9f012529403d18b035001c5c6df34c002b409e915860215477613460e15c001b409ed45e8c345a9ec4569644524bf34d001b494be345001b41002a4d001a49002a45001a4196015e88d1526021465c414582813a77e13669312a5de12607604d0008499eb04500084111901d0750159e21449e925c001a505c415468014480313460315c9e31505fd03c9e10309e75689e6560001c5c5df35c78025c60214c9e01409e505c0028509e34509e214c9e104c001a589e025477524460115c00294c4c6144 12 4095 5 31 11 2047 24 16777215
def cc_3_80 : Nat → List (Nat × Nat) := unpackCursorV4 0x851082013f17c2f81f03e0766c2d802f15c296528223422804f89f03e07c08f1101a8304600b103404008001 0xa23468a22460a0745ca21458a064549bd450a20258a1f254000b5ca1805ca1705c000b58a18348a17340002a40a0746c9bf468a06464a1d460a1c458a1b450002b50a1a26ca19260a1606c002860000b54000b50a14468a13460a0745c002c58a06454002c50002b58a12354a0c254a013649f2348a1025c9fd244002a34002b50a0e45ea0d4529f234e9c234da0c256a01255a0b24ea0a24d002a3e002a3285613d77c13528502da0902560e15c0019501a505c000850000b5c000b48a0746c002c68a06464002c60a05458a04450a0336c002b60a012589f1238002b5c 11 2047 4 15 11 2047 24 16777215
def cc_3_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a00a00a00a009469409409408c48c08c08c08c084459658058058052352046644144042142005f040021020020001 0xa3c45ca3b35ca3a25c60e15ca3605c001850000c5ca3835ca3705ca36050a3235ca3115c0019501a505ca4445ea2a45da4335ea4235da4125ea4025da3f15ea3e15da3d15c00195960c155a39152001951001950a3505ea3405da3305c0008591a4055a30052000851000850a2e35ca2d150a2c05ca2856ca2b564a2a35c9fb2649f5238002a34000b545c5350a2245da1b455a0735ea2835d002b4e9bd34aa1d346002b42a1325da0d25a9fc256a04255002a3da0d23a1b6239a27236002a35002a341b523193a15988e15196413d001939a2613500193147205d3eb05546d03d000839a25035000831000b54000b40 12 4095 5 31 11 2047 24 16777215
def cc_3_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6138216ec35d01ba0172067cd294d4d0a980530025814b0096012c01d903a027204cc31901320030686000b02140416242018283050006080c00003 0x1a38a62234a6116ca601644dd15481014c4bf13c002818a5f01423f254002a4c000a3c00283824c034002b4c002b44000a3c29704c24c02c0028201af024000a3447825ea5b25a3f4256a5a252000a4e002a4a002a46000a42002a3e000a3a000a36002a32a5912d00192907912500192147505e00285200284a00284625403e00283224c02e00282d00281a078016ab845f002c5bab5457002c53ab435fab335baae35aaad357aa8356aa7353002b4f002b4eaa534d9f33479ef345002b43002b42aa325fa9825ea9225ba8925aa87257a7d256a78253a6e2529f3247a6d2469ef245002a3f002a3e002a3d96715f93c15b8c515789015300294f82914b78114700294370d13f69413b5e0137542133a6c12f6d512da6a12b001929a69127a64125a5e12300192147405f00285b3f005700285300284f00284b00284700284329803f29603d00283b19203718f035002833a5d02f24b02d00282b000829a5c027a5802500282300082111a01f00281b077017002813a4e468a28460a06454a12354a1f254000b5c000b4ca4d45ea2845da55346a54345a0e25a9ff256a53246a5224561314d001949a511450019411a804d000849a50045000841a2e354002a34a4e56ca44564a4d35c9fe264002a3c9f52305c6358a2345da1c455a06356a44355002b4e9bf34aa21346002b42a1425da05255002a3d1b5239002a351b623193b15988f1518c313d001939a4b13500193147305d3ec0553ee03d000839a4a035000831a3c458a2d450a38348a2c340a0746ca44458a2b450a0336ca1a26ca4816ca47160a4606c002860000b5ca3c150a3805c000b5ca3b150a32050000c5ca3a150001c5ca3705ca31050 15 32767 7 127 11 2047 24 16777215
def cc_3_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa0c7ac60c41c02be1b45b21b20b01ac2ac0a82a61a60a6087053a4664413e3364360360360341058040002000000000 0xa8545e9bf45da4235d002b59a06355002b51a8434da8234513925d002a59138255002a51a81249a80241a7f15d0019598c915500195196d14d8c6145a7e05d0008593f405500085147904d3f1045a7c25ca7325c000a4c000a34a7436ca7b364a7a254a7924c9bf23c002a34a7625c000a54a73244a7325c000a4c000a34a7735aa753569c025ea7425da1d246a722459ca23ea7123d6da12d001929a7012500192124e02d000829a6f025000821a0745ea2a45aa06456a4d4529bc34e002b4d9f525aa0c256002a4e002a4d002a3e9bc239002a32002a3160114d0019495c414500194100293d78313500284d00084900284500084100282d0028256df3546cd25478424c001a3ca6b1386d7134a63124a6b23c001a305ca1349f0254001a3c6d712ca62120001a4ca6834d9f034596b25ea6725a8c9256a66252001a4e5f224a5c4246001a42002a3e001a3a001a36002a3282a14a7821466e213e5431326d712e4bf12da6502d0008290790250008214c8144a6312c 12 4095 5 31 11 2047 24 16777215
def cc_3_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a22a20a01a00a0063f5e25c15a15a05624874424214204014003a33a03a01721600a60a0062060060022001000000 0xa54a73244002b5c9bd45ea7445daa235daa0355a0734d002b49a54345002b41a9f25aa9e259a9b256a9d25113924da9c24a002a49002a48a9b246138245002a4196e15d8c715596b14d001949a9a14500194147a05d3f205547804d000849a99045000841a7c254a94024000a4c000a34a9425ca86254a9736ca85364a96254a9524c9bd23c002828a93024000a4ca8d024000a341af024a86154a8d14400092c9be256a85255a21246a912459c723ea9023d6dc12d001929a8f12500192125102da8e02a000829000828a8c026a8b025a8a024000821002b689c1364a883589c026ca85258a7b250000a5ca86024000c50a8305c000a5c 12 4095 5 31 11 2047 24 16777215
def cc_3_85 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5038a03100d51a5f96be015c42b80550496292411f8a3f007e00fc01f802c26520ca401480290052006c70909120012242400186020204000408001 0xa1024400293497435eabd35a8d1356abc352002b4e001b4a001b46002b4260423d001a395c4235001a3194015a8ce15600294e00294200293e00293d69612a5e312600283d000839002835000831002819002811002c5f002c5b002c57002c53002b5faca35e002b5b002b5a002b57ac8356002b53002b52002b4f002b4e002b4dac425fac325babf257abe253002a4b002a4aaa5249002a47002a46002a43002a41002a37002a36a6d23597215f93e15b8cd15789215300294f00294d00294b00294778614500294300293f00293d00293b001939002937abb13500293300193170e12f69512b5e212754412300285f00285b00285700285300284f00284b00284700284300283f00283d00283b00083900283700283500283300083100282f00282b00282700282300281f00281b002817002813a79358ab9354aa226ca84264a0725c9bf258a422549bd250aa114ca83144ab736ca95360a5426c9bf268a062649bd260aa025ca82254ab606c0028609c13549d3254aac4649f2454a9e36ca81364002a5ca962549bd23c002a38002a349bf230a9f35eaa435da88355a773529f53469f23459c1256aac255002a4eab224dab1245002a42a7723d002a3a002a36ab0235002a3428602daaf025aac3589f13449d726caac45e9c245d002b59002b51aab25eaaa25da9b24ea75242a0c2369f123597114d8cb145aa905d190055a9d36ca80364002a5ca7a2549c224c9bf23c002a38002a349bd230002b469bc345002a46aa62459ce244002a3e002a3d6e012da68125aa4368002b589c1354a97268a742609be254000c54aa105ca76244 15 32767 7 127 11 2047 24 16777215
def cc_3_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd0188271006102c201800adc4db80b701680ec41d703ad03580648d4900910318150e4a1802d2c5a0054c0a801402280030405020a0014002408009 0x1a38ae423452a16cae315cae115487714c4c013cadf018ade014ad7028258024ad601825701428c26cadc25cadb25448e24c000a3cada128ad9124ad5038256034ad7244ad6124acf024ad513c000930155034000a3c25602cace020000a54000a3415825e000a5a000a561d8252002a4ead224a2f1246002a4213223e000a3a000a36137232ad112d00192907c12500192147e05e3b605233704a2f004626c03e14203225602e12f02d0ba01a07b016acf02c000938ace13413c06c3ae04c12f03cb3345fb3145bb2d457b27453b1c35fb1735dafc35baf035ab25357b21356b1d355abe34faa734b9f43479d0343b1c25fb1925eb1725db1624f002a4eb1324ba6e24ab12247b09246afe243002a42afc23faf723eaf023d98e15f94115b8d315789415385814f82b14b7a714773f14370f13f69713b5e5137546133aef12f6e512daed12b001929aec127ae6125add12300192149405f42905b3f80573b505339104f33504b2ef0472d204329903f1f703b193037141033ad802f25502dad402b000829ad3027ad0025acd02300082111c01f0b801b07a01702e013002c5e002c5d002b59002b51002b4d002b49002b45002b41ac625dac1255a0724d1b6249a522451b524197414d001949acb14500194100284d000849002845000841002c5e002c5d002b5d002b59002b55002b51002b49002b41a4025d1b6259a062551b5251ac524dac0245002a3a002a36ac915d0019598d115500195100285d000859002855000851000c54002c58ac7454ac636cac5364a0735c002b58a40354002b509f53449f6244000c50ac246c002c60a5236c002b68a06364002b60ac135cac0354a0c234 15 32767 7 127 11 2047 24 16777215
def cc_3_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc9ba1b24b20b01ae1ac18167e17e07e07c17c07c06a95e65c15634e44e04e04e04e048311c100084080080042040002 0x2b5cb073549cb26cb0524c9bd23cb04128b02124b00028aff024afb25caf246caf5464afd364afa26cafb254000a5c000a34af335eafa35daf9355af83529c234a9f5346138256af9255002a4e9bf24aa21246002a421b523eaf823d4c212d0019295d812500192113202d00082915d025000821af425caf4244af6356af5355af325eaf225da7724aaf12461b62361b5235000a346ee36c70726c98424c001a3caee1386e7134ae5124aee23c001a305d1134aeb26c001a3c6e712cae4120002a4cae8244057124aeb35daea3555d425e001a5a001a56657252002a4eae924a7ab246002a424c223e001a3a001a3650c23297615e89515282d14a7a81466f013e5471326e712e4c012dae702d00082907c0250008210bb01903001151b15cae2144ae512cae0018001928ae2124001928ae0124 12 4095 5 31 11 2047 24 16777215
def cc_3_88 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80c2bba4b81b618b68a07897237016e16265a45815805805235205205204c315c1400c40c0082080080042040002000 0xb1835eb1b35db2025eb1f25db1e25caf923eaf523d6ec12daea1251f8039143031af2368b18364af6354af323c000a54000b5c1b545eb1b45da0734d002b49a54345002b41af325aafa259b1a256b1b251b1a24613824588515d8d41555d414d00194966014500194115804d0008491db045000841b18356afd3551392561b5255000a54afa23eaf223d6ee12daeb125b15258002a50a1d244b08244000a34b1535ca72354a7734ca9d26cb1424c002a3c002a5ca72248b07240af123c000b48b06238b10134b0f038130344001948b0b144a0745e002c5a002c56a4d452b1135eb0e352a7234e9bd34daf125ab0d256002a4d9bf249002a459c7241a7a2399d1231b0c14d0019497ab14500194185a13d7a9135b0a04d0008492f10450008413380392d4031b0824cb0623cb03124b01028b06244000a34002a4cb03244002a4cb01244 12 4095 5 31 11 2047 24 16777215
def cc_3_89 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b0b160224144808704fc25f803d8378065734a80910822004204840108021003c0c7800f001c043408680070c0e00160c2c005800b00002c0000000 0xb3f16c0009601560641ee05441f0341c105c0028501c005c001850000d6c19846cb3d36cb3c3603fd26cb3b16cb3a1601bf05cb37050002b50001950b3805c000968b371641be06cb5745fb5445eaf745db7f35fb7b35db7935b002b59b74357a2f355b70353002b51b6e34fb6a34bb63347b5b343b5a25fb5825eb1925db5a24fb5824eb5724bb54249b25243b21242b1d241abf23faad23baa823aa022379f72369d2233b5315fb4f15db4d15b001959b48157635155b4415300195199414f98f14d94214b8de1478d614589614385b13f82e13b7b013774113371012f69812b5e7127548123b4305fb4005db3e05b000859b390571bd055b3605300085149504f42b04b3fa0473b804339303f33903b2f20372d503329a02f1f902b19502714402311e01f0bc01b07d0170310139fd24cb14358b34354a0725c002a58002a549bd250002a4cb11244b32244b3026cb2f06cb2e06000294cb10144002a4cb0f244b05348b2c344002a5cb0e254002a4c9bd248a4d244002a40b2b148b2a144b29048b28044b1835caf5358b2626caf545eaf845db2425eb2325db2225cb1a24eb1824da7523ab0d23642a0493b7041 15 32767 7 127 11 2047 24 16777215
def cc_3_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046023010888024001d56e247103881996c065f0af8170685a4109e14f007423a01c08bd25e02f0160c98c4632110f8807c001 0xb62454b6136cb60238a00234b5f138b5e134b5d038b5c034afa56cafd45cb56258b18250b5645eaf345d13835e13935d000b5caf634eb1834d9ff23db5923599114d8dd145af336cb5635caf5350af623cb5635eafa35daac34aa0134613825e1b625d000a5cafd23eaf523d70012db55125001d6c70045c884450b4e1686401648d914460e15cb5135c002b5004c15c4c245d001c594c1455001c517b235d002b59b52355002b515d425d001a59662255001a516401565d215594314a8df14685c13e74313269912a5e812607e05d000859b500550008510be019034011b46154b4e26c001a605d216468815492113464115cb4715063715c001950001d6c5ea46cb4c36cb4b3608e126c64015cb45150b4a06cb49060b47350b4615c001850001a68b452648d825463f16c88415c4f9154000d6cb3f0681bf064000c501a505c000a5004b05c13245d000c59131455000c512f335d002b59b42355002b5115825d000a591df255000a51aa923a9f823607e15d001959b4115500195199014d8d71451bf05615605542c04a3fb04639403e2d70321fa02a19602611f01e033012b38054 13 8191 5 31 11 2047 24 16777215
def cc_3_91 : Nat → List (Nat × Nat) := unpackCursorV4 0xae1ae0a8375a7216856806426406024e94e04e04833c63a13433403403212281e21c11c01c01c018202b020001000000 0x5d334c15734cb7d14c001940002c5e9bf45a9be456002c52b6d35ab69356a43346a06345a0724d002a49a52245002a41ac223da032357b214d001949b7e1450019418301397441312f304d000849b7c04500084133b0392d8031b73344b7a46c002c60a06364ac0354b6b234a3b35cb72350a3235c002b50002d6ca0546ca4335cb71350b6826cb7816cb77160b7606cb75060b7335cb72150002850002c68b71464a4236c9f92449c1238a00234002a34b6f46c9ff24ca75240000a50b6d46c002c609be36c002b68a06364002b60b6c238b6b234000b5cb65050000c58b6535c002b50002d6c9bf568a06564002d60b6935c002b50b62340b6826cb67260b6606cb64060002a40 12 4095 5 31 11 2047 24 16777215
def cc_3_92 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0b7052c835881ae075412a805500aa012462480480290012002400480087130416040bf037b06f209e00ae1c5c00b4096802c025800a21c1a58006 0x2b5cba03549c6264b9f24c9bf23cb1b35daf835aaf6356afd35513925eb1b25d002a4e9bd24aa1d246002a421b623eaf823d4c012d0019295d112500192112f02d0008291550250008217003646f72648e524c001a3cb9b1386fd134b94124b9b23c001a305d8134b55264001a3c6fd12cb93120b9835db55355001a5e63125a5d2256001a52002a4eb9724a7b5246002a424c023e001a3a001a3652923294515a8e315670313e54b1326fd12e4c212db9602d0008290810250008214fb154b9412c001a38b9323450b164b9215cb9115492914c4c213cb90018b8f01427826440024c000a3cb8c038281034b86024b8c13c00093015d034000a3c28102cb85020000a5c1af024000a34aaf34aa09346000a5e1ba25a156256000a52002a4eb8924a2f6246002a4212f23e000a3a000a3613b232b8812d00192908112500192142e05a3ff05639904e2db04228803e14703228102e13202d0c101a080016b8404cb8602c000828b84024000938b85134136064b8305cb8205442304c13203cbc545fbc345bbbf457bb9453bb835fbb435ebb135db57357b54355afc353af0352ac334fab334baae34aa0f347a083469d4343b57257bb0256b54255baf24f002a4eba924ba8924aba8247ba2246b9e243002a42afc23fb9d23eaf023d99515f94415b8e215789815385e14f83114b7b314774514371113f69a13b5eb13754a133b9c12f6fb12db9a12b001929b99127b95125b8e12300192149605f42d05b3fe0573ba05339804f33c04b2f40472d904329b03f1fb03b199037146033b8d02f28002db8b02b000829b8a027b87025b8102300082112101f0bf01b07f017035013002c6cb7a368a433649ff24c9c12409fa234 15 32767 7 127 11 2047 24 16777215
def cc_3_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d40d40d40d40c67c03c00c00c00ae9ae0ae09c96d86065c25a15a05a05624873c63c03c038238038005a040021001 0xab0348bbe344b6f244bbd148bbc144bbb048bba044b56364af2360b26254af845eaf245da0e34dbb7345b1a256b56255bb6246bb5245b22244b56356af9355bb3256bb2255b1e254b1b23eaf223d70112db98125af945e1b645da4235d002b59a06355002b51b1a25e13925db1a24eaf9249af6242afd2419c123aa0c23663f15d0019595d215500195188414d8e41451be05d000859156055000851ab2358ab03489f5344bae258002a50a21244ba1244bab024000a34bab24ca8d244bae35ca91354a81264bad24c002a3cbac028baa024a773589f5354ab1348002a5ca91248ba0240000b50ba605c002c5ea2a45aa06456002c52ba735aba5356a9134e9bf34d002a4d9bd249002a459ca241a962399d5231ba414d0019497b514500194186013d7b4135ba304d0008492f604500084139b03d2f5035ba124c000a34 12 4095 5 31 11 2047 24 16777215
def cc_3_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60f8c031015f06b80d7002e004f1a9e013a06602c98592031e0e301c5818904da71b4035826b00d209a4031071796280c50006080c001408280000a 0x5ef46c001c5c97c244bdc158661154be0048bdf044bd6144bdd04499926cbdc25c001a5051e16c8d41646601546ee56c8d4564001c5c99816c66114cbd51404c045e001c5a001c564c3452bd934d002b497bb345002b4164224d001a495d2245001a4198d15e89b15266114e5d414d83513a7ba13669c12a5ee126bd804d00084908404500084112601d083015bd614c001a58bd525468d16c5d415c86e13419d46c000c5c488244bd20581dc054bcc044bd215c0009501db054000c5c1dc04cbcb040000c54000a4805004412f45e000c5a000c56133452bcf34d002b492f9345002b411ca24d000a49156245000a4199715d8e8155bce14d00194908414500194149305e3bd0521dc04e15804d34003a2f80361fd02a19c02612401e039012bcc04cbca01c000848bca044000958bcb1541f206c15805c3ac034bc902cbc8024b1c45fb9d45eb1745dbff35fbfe35bbfb357bf4353bf234fa4f34dbf034b002b49bef347bea345be1343002b41bb825bbb425abb1259b5a257b58256b1c253b17251b5a247b58246bb0245ac423fab423ba112379d623399a15f99615d94615b8ec1578e715589a153bde14f65914dbdb14b001949bda147bd7145bd414300194186113f83313b7b913774713371212f69b12b5ed12754c12349705f42f05b4020573bc053bd304f1da04dbd104b000849bd0047bcd045bc704300084139c03f33e03b2f70372dc03329c02f1fc02b19b02714802312301f0c201b082017037013a0e35ca77350b61254b9f348bc4344002a5cba7254002a4c9bf248a2a244002a4000293cba6134bc236cbad360002a6c9bf268a06264002a60002a4cba5244bc106cbc0060 15 32767 7 127 11 2047 24 16777215
def cc_3_95 : Nat → List (Nat × Nat) := unpackCursorV4 0x9219209208a48a08a08a08a08a08a070d6e16266015a35245014e14e04e01f81e01a21a0162160160160160049040002 0xb30354b3246cbfa350bfd06cbfc060bfa464002c58bed454a0735c002b589c0354002b50bf9238be6234bf8138bf7134bf6038bf5034000b48a1346c002c5cbf1358a553549ff254bf3244be9344bf145c002c50a54354002c6ca5534cbe8340b59244000b5cbe7234002c5d9bd459002c559c0451a5535ea0735dbee34ebed342a4025d002a59a06255002a51bb724ab59246ac723da12235bec15d0019597bb155001951beb05d0008592f9055000851be935cbe7234be7344000a48002c58be8454ac636ca0735cbe6234be5138be4134be3038be2034bdd04865d044 12 4095 5 31 11 2047 24 16777215
def cc_3_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xc901b822b781b780b780b780b780b486b480b480b1869da889a889018900868574a4740174007400740074007106710071006e06592a442a302804d704010008 0x2a34a0735e1b635a138356a4d352002b4e002b4a002b46002b42be625ebbe25aa00256b2c252002a4e002a4a002a46002a42002a3e002a3dc1e13d00193966c13500193171812d6a112966a12555212100283d00083900283500083100282d002829002825002821be7344654358c19350623348002b40c1803c002830c1615c50015400294c4d2144002818c15014002b4f002b4b002b47002b43c1c24fbbe24ba00247a27243002a3f002a3b002a37002a339b014f94a14b90214789f14300293f00293b002937002933c1b12fc1a12bc17127c1412300284f00284b00284700284300283f00283b00283700283300282f00282b00282700282300281f00281b002817002813002b4f002b4b002b47002b43bf824fbbd24bb5f247b2b243002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181b001817001813002934001a54001a44002924000828c1002476735e001b5a001b567f6352002b4e001b4a001b46002b42c1123d71723966c235c0f23199d15e94915a76115689e15200294e00294a00294600294200293e00293d71512e6a012a66912655112200285d00285500283d00083900283500083100281d00281900281500281199e344653358c0a350622348002b40c0903c002830c0715c4ff15400294c4d1144002818c06014002b4f002b4b002b47002b43c0d24f94924b7612477ca243002a3f002a3b002a37002a33bf714fbbc14bb5e147b2a14300293f00293b002937002933c0c12fc0b12bc08127c0512300284f00284d00284b00284700284500284300283f00283b00283700283300282f00282b00282700282300281f00281b002817002813002b4f002b4b002b47002b43bf624fbbb24bb5d247b29243002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084d00084b00084700084500084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813002b4f002b4b002b47002b43002a4f002a4b002a47002a43002a3f002a3b002a37002a33bf514fbba14bb5c147b2814300293f00293b00293700293300292f00292b0029270029239af04f94804b90104789d04300283f00283b00283700283300282f00282b00282700282371401f69e01b66801754f013002c5f002c5d002c5b002c5a002c57c2d456002c55002b5fc2b35e002b5d002b4f002b4e002b4dbf425fbb925bb5b257b27253002a4f002a4b002a47002a43002a3f002a3d002a3b002a3ac28239c1f238002a37002a36c1d235c13234002a33002a319ae15f94715b90015789c15300294f00294b00294700294300293f00293d00293b00293a001939c12138002937002936c0e135c0413400293300193171312f69d12b66712754e12300285f00285d00285b00285700285500285300284f00284b00284700284300283f00283d00283b00283a000839c03038002837002836002835c0203400283300083100282f00282b00282700282300281f00281b002817002813a76244002c5c9bd458002c54a07450002b58bee354c00248bf3244 16 65535 7 127 11 2047 24 16777215
def cc_3_97 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a80888488808880888088808880870386027c9368a8424d41024100400240003f02359335012b142b00298318a2180118001800180017021700170014060028 0xb6535cc3f15c001950c3e05cc3a25cc39250c3805c000c5c002b5c002c5e002c5dc4335e002b5dc4334e002b49002b42002b41c4225dc40259c3d255c3c251c3b15d001959c37155001951c3605e00285d2fb05c002b4f002b4b002b47002b43bfc24fbc024bb64247b2e243002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813002c5f002c5e002c5dc9135fc9035ec2b35dc9134fc9034e002b4b002b49002b43c2d342002b41c8f25fc8c25dc8925ba89259c85257a2f255c81253c7d251bfb24fbbf24bb63247b2d243002a3fab523ba15237002a33c7c15fc7715dc7415b001959c701577d4155c6c1530019519b214f94d14b9051478a214300293f83613b7bd13700293371a12f6a312b66f127554123c6b05fc5d05ec5705dc4505c00285b000859c440572fa055002853c35052000851c340504a104f00284b41304700284300283f00283b00283700283329d02f00282b1e302700282312701f00281b085017002813c2f05c002850c3104e002842002b5cc2f25c002c5e002c5dc3235e002b5dc3035cc2c34e002b4dbfa24db62245002a3a002a3694c1498a114100293a002936c2e05e00285200283a002836000b5c002c5e002c5d002b5a002b59c2c356002b51c2c346002b45a0724d9ca249a522459bd24176714d0019497fa14500194100284d000849002845000841002a30c2a02c000820bf935eab035ab60356b05352002b4e002b4a002b46002b429c025e1b625a1382569bd252002a4e002a4a002a46002a42002a3e002a3d71913d6a213966b13555313171712d001929c2912500192100283d00283900283500283100282d000829002825000821b06244c2403c002830c2215c50f15400294c4e1144002818c21014002b4f002b4b002b47002b43a9c24fab024bb60247c27243002a3f002a3b002a37002a339b114f94b14b9031478a014300293f00293b002937002933c2612fc2512bc23127c2012300284f00284b00284700284300283f00283b00283700283300282f00282b00282700282300281f00281b002817002813 16 65535 7 127 11 2047 24 16777215
def cc_3_98 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc06a53483a01d006803287064800bf05f80fc07e03f01f80fc07233901c80dc26e03701a84d4066109a810e0410200100002000 0x2c5e002c5d000c5c002b5e002b5d002b5cc6a25ec5525dc6a23e002a39c2e232002a31c6915dc68159c65155c64151c6305dc62059c5f055c5e0511af0241a505cc5a25cc5925006205c002c5d000c59002c55000c51002b5d000b59002b55000b51002b49002b411e625dc5c259c5b25529f25108715d001959c581550019512fc05600285534504e00284a41404600284200283e00283a00283600283229e02e00282a1e402600282212801e00281a086016002812002b4c002b4c29014c00294400293cc51134c50018c4f01400284cc4c044c4a15cc4915000283cc47034002b4f002b4b3a1347345343c5624f002a4b499247002a43c5523f002a3b002a39c36237002a33002a31c5414fc5314bc52147c4e143bfd13fbc113bb66137b2f13300292fab612ba16127002923c4d04fc4b04bc48047c460439b303f94e03b9060378a303300282f83702b7be02700282371b01f6a401b670017555013000d6c002c6c002c5c41536cc3606c2fc05c002850000b5cc41024 13 8191 6 63 11 2047 24 16777215
def cc_3_99 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0bb8b05b00a84a61a417587216e25c95825044c236b3603603222851e51c11c01631601600e40e00e00a20a00a0005 0xbad35ab67356a9534aa1934613925e002a5a002a561b5252002a4e9bd24aa1d246002a429bf23ea9023d6a613955913171d12d001929c7f12500192129f02d000829c7e025000821001d6cc761687e0164c6306cc3b060001a5c001a4c000828c7b02460e15c001b50002c5d001c59002c55001c5176735d001b597fe355001b5167325dc7a259c7925571d2517e015676615594f14a90814683813a7c113671c12e55812208705d000859c78055000851c6e15400285c000850c7626c001a6076616481715492f144c6206c001860002818c75014c6105cc3a0507e115cc6f150c6005cc39050000c58002c50001d6c7c346c90936cc7326cc722607e015cc6d150c7106c002860c5f05cc37050c6f250c6e15c001a68c6d2647df16cc5e06c001860000d6c002c6c0028682fc064002860002a5cc3e154a83144ba6134c4145ca1835cc6705cc66050c38054818044001c5c7c035c90725cc6115cc60150 12 4095 5 31 11 2047 24 16777215
def cc_3_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa98864986008287769876806a986a805e985e805d82509a2b4b280623892105208120801498140113020e890d820b840a82050b050005000402018501800003 0x2c5e000c5a000c56002c52002b59002b51002b4d000b49002b45000b41ca124d2a42491e8245ca0241c9f14d0019490891450019414a005e00285230204e00284d00283a002836002c5f002c5e002c5d002b5bc9b35a002b59c91357c90356002b53002b51c91347c90346c9a345bff25fbc525bb6e257b33253cbb24fa4f24dcb924bcb6249cb5247cb2245caf243a6e241002a3fab823ba1e237002a339b515f95215b90d1578a7153cae14f7f814dcac14b001949cab147ca7145ca414300194100293f83913b7c413700293372212f6aa12b67912755d1234a205f00285b416057002853ca304f30104d00284b000849ca2047c9e04500284300084100283f00283b0028370028332a202f00282b1e702700282312a01f00281b088017002813002c5e002c5dc2c356002b55c9c346002b45c30344002c5e002c5dc2c35e002b5dc2c34e002b49002b42002b41a4025d9bf259a062559c72517df15d001959766155001951c3605e00285d2fb05c000859002855002852000851000850b9f35ab6c356002b4e002b4213925e9bf25a9be2561b5252002a4e002a4a002a46002a42002a3e002a3d72112d001929c9912500192100283d00283500282d00082900282500082113935ea2a35aa063561b5352002b4e002b4a002b46002b42bc425ab6b256002a4e002a42002a3e002a3dc9713d00193967613500193100283d00083900283500083100282d002825001a5c001a44001b5e7cf35a766356001b52002b4e001b4a001b46002b42c9523d721239676235c9423195115a90b15600294e00294200293e00293d00285d00285500283d000839002835000831002819002811002c5fc9b45e002c5d002c57002c55002c53002c52002b57c9a356002b55002b4f002b4e002b4dbfe25fbc325bb6a257b31253002a4f002a4b002a47002a43002a3f002a3d002a3bc98239002a37c96235002a33002a319b415f95015b90a1578a515300294f00294b00294700294300293f00293d00293b001939002937c9313500293300193171f12f6a812b67512755b12300285f00285d00285b00285700285500285300284f00284b00284700284300283f00283d00283b00083900283700283500283300083100282f00282b00282700282300281f00281b002817002813002d6c002c5c002b58002b50c5506c002860002c5e002c5d002b5e002b5d000b5c002b4e002b4dc6a05ec430529c756cc8b268a41264c6906cc4206060f25c002c5d1b5459002c55139451a0735d002b59a54355002b51a41256a06255bc224ab68246ab723aa1a23667315d001959c8e1550019516a712955a1211e605d000859c8d055000851c8425400295c000950c8b36ca90360a06264a82254ba5244c6806cc40060002828c8a024c6704cc3f040a3a25cc83250c6605c001850000c58002c509bf56ca1c46cb6936ca4125cc82250c8816cc87160c8606c002860c6505cc3d050c8425cc83150a90368c82364a4026cc6406cc3c0604ea230c8002c000820 16 65535 7 127 11 2047 24 16777215
def cc_3_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc5da1d43d40d40a96a23a20a207767607416a56055e15835235204e24c12162001e1145086004000000000 0xa2246c9bd45cbee344cba258a53254cb1244cba35ca71350a52254c0035eb14352a7934aa20346002a5e1b625a138256002a52002a4e9bf24aa21246002a429bd23ea7123d72412d001929cb81250019212a402d000829cb70250008219ca45ca5324ccb0240002c5e1b645a138456002c52a4234d002b49a06345002b41bf325eb34252a5324ea0724dab923aa1f236cb414d00194967a145001941cb304d0008491e8045000841cb124ca71358cb0354aa226ca0725cb112447c646c001c5c9a8344cad1587fb154ca6144cad25c001a507fa154001c5c7fb14cca5140001a54001a4c001b48002c5e001c5a001c56002c527ea34d001b49766345001b41caa24d72424967a245ca92419ad15e8a81527fb14e76714d83a13a7c5136ca804d000849089045000841ca614c001a58ca525482216c76715c881144002d6c002c6c000c5c49d344002858302054002c6c000c5c30204c002840 12 4095 5 31 11 2047 24 16777215
def cur_3 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_3_101 (Nat.sub p 3232)) (cc_3_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_3_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_3_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_3_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_3_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_3_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_3_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_3_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_3_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_3_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_3_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_3_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_3_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_3_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_3_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_3_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_3_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_3_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_3_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_3_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_3_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_3_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_3_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_3_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_3_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_3_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_3_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_3_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_3_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_3_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_3_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_3_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_3_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_3_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_3_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_3_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_3_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_3_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_3_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_3_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_3_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_3_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_3_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_3_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_3_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_3_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_3_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_3_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_3_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_3_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_3_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_3_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_3_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_3_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_3_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_3_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_3_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_3_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_3_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_3_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_3_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_3_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_3_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_3_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_3_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_3_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_3_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_3_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_3_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_3_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_3_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_3_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_3_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_3_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_3_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_3_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_3_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_3_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_3_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_3_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_3_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_3_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_3_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_3_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_3_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_3_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_3_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_3_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_3_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_3_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_3_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_3_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_3_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_3_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_3_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_3_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_3_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_3_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_3_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_3_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_3_0 p) (Nat.blt p 32)
def f_3 : Nat → Nat × Nat := unpackForestF 0xc9e49f974d7327925e5b925cb704b93c92727923e5994dcb309b93c9172c526658354c9e48793c53f2b52e64f14bc9e28f9509372a120e5404dc9e28b94c5332952a64f143c9e09f93c11f27d26e4fa41c9f29b93c114005a7e4e346c938bd926d5b26492e49a39c9727b9268d72511ee4a231c9326a002d2f0d1a7e1a34ec344bf91a5572342ae1a25dc8a6d99140930d12de4316cc862c190c1b30d12be41a5cc832a1904d930d129e4002cc7e24b8fc0970d128e1a15fc7b0498f09671e12ae3c055c342bb8ea9b31d40a61a15bc714d98e29831c43661a157c6e4a18dc5731b53261a153c340bf8bc8fb178aee2f159c660b98cc143178aae2f151c5e0bb8bc167180ae630150c5e0ab8bc1470d02f62c259c584ab8b29731652862c155c340bb88c93f1191fe2314fc4629788c51f13c9a627818c4f02988c50f11827e26044c46097892573124a8623047c4706988c10f0d02e61a057c3669d86c9771041261b259c3e2b987c1730d92ae1b251c362bb8709730e12861c05cc362ab86c17b0d02961a05000168f85cd7b0c42761735cc2f4b985c17b00a2b616346c026bd8540b30a492e01239c204878404bf08095e1203cc2024f8425730840a610123c0247183c4f70091ae0a24fc1425f8284af061a860c03cc1424f82a5730540a60a123c024698044e303d1ee08024c0f4638044d701527e0292fc05257812d430241e602927c062b980c05301491e01134c020718040d0005a1e00248bc76bf78ed6eff0365fe060bc76af7eb192fd51c5fa938bf52697ea0e2fd41a5e3b53bf348978ed3efc62e5e3b4bbc768f7d6d3afada15f595dbeb0bb78ed16fa5ae5f1454be76897c48d2f889c5f1134be20717c40d2f1da1def848bdf08978e53ef74225ee25cbc729778e51ef61a6dec04dbc728b7ac532f552a5e3943bc709f7a4572f1c25de3847bce69b79c536f1c22de604cbc82a9794112f20165e4024bc708600293ee062fde2344b818b7780db2f00365e0060b818af774d12ee8a45dd144bba091774112e0629dc0b5fbb568b76a91aed522dc0b5ebb24ad764956e05aedc0a56b8149f754d72ea9265d5028bab499754092e0525dc0a47ba36b574c172e8dab5d194dba309b70291ae85265cfb54b9f49970290ee051f5c092fb9b4797024aee0493dcb35db9649572c0b6e0492dca12cb8f46971e572e3caa5c7818b8f02970248ee0417dc613cb8105770209ee21255c412db8104b70c0b2e089a5c2024b820b9704152e0411800a4bb366bf6f8516df4a65be045b366bb6f51b2cd9addba96cb752c16ea1b2dd43059b357b726b96e4542dc63259b353b6f8d966cd3edae365b5a38b6b46966cd2ed91ae5b226cb644c16c81b2d95ae5b2060b3668f6b9152d71b65ae238b5c2716b84d2d701c5ae034b3668766c93ed651ad9b24eb364976aad7ad5492d9b249b362bf6a0d56d45ae5a8055b362bb69c9b2cd8adda4b6cb496c16921b2d243059b157b466a168c572d153259b153b360bf682d56d04aad9b05db3f2d966c16ece9b659d360b3a2d9674582cd82bd9c05cb372c966c14c00523d9a354acd8bf664912b362dd9726cb2e0d965c182b362bd94344b28291650512ca024594044acd8a764c9b2b35abd9125eb224bb644972b35ab58f25eb1e4bb63c972b35aad66a5fb1a4a363491ab352f58c356acd4bb59a93ec51ae58a24cacd49759a91ec29af587934b0f071614d4ac292b58514db0b289614136b352358424caff6a960c912bfd2657f928b034895fe492c052257f828aff04959a90ebf5b2566a3fafb4a95f0d76be12ad7c23dacd47d5e2d5abc5aad7a244af14bd5e2976bc523566a3dacd25f5dc8f2b3495d66927ae76bb5ced56b9d25574244ae705b59a496b949656f234ade2b95c4492b78aa570124ade0315bc052b3491d6ca5cad94a95b24a2b649256682fad64895ac492b549e56682bacd04f5a292ab4496d66825acf05959c4d2b3411800a43acb28b576d7ab24aed5db56ac58a958adb2b15b255da5fabb4b75811b2b01ae560354abb4af57694eaf1ad55e352abb26a0028feae5aa52c45fab66d956c1b29622bd2c35fa586b755e936abd22d57a35aaf04b4b0d6a961abd54c5eaa94bd552976aa42ed2c356a586a754c916961a6d52368a584bf532d76a842e54cb55a994b5532966a6528d4ca4aa9948d532516a6422d2c25ea936d9526952a4d2654a25ca930494b096ea2922d4523da8a24b5140aaa34a2545026a8a04b5140929612d544358a584af50c0929fa2f53f34da830b94fcd169f924d3f241a7e2bb4fc1769612b53e25ca796c94f29529e52652c253a6f6b54ec9729bdab537a5da734b94de9169bd1ed37925a6f04b4b094a9612352c12fa6b4794b04ae96093d32b4da654b54ca94a99416d2c125a632594be8d297cb652f964a5f0294b048e96017d2c027a594b54b294a96496d2c0250014773b317e941a3528345a5048d4a0916940a2d280459d98bd49b5b2935ae4ecc5ba4a26b4940d67662d52316ca462c148c1b27662bd1845ea306bd460d768c12f51825da302bd4605768c0ae51d45ca3a6b94749728c0a951b35ca360b946c1428c02f51805da300b9462d728c4ae5180529d98ad458d728b0a851605ca2aac9454d7276629d12b5da2546d44a4d68941acecc52a1f8d143f18287e2c50fa58a1f4a93b2d7e85a3050b458a168a142c9b28593050bb48a1768142c1b2765abd09468a128c1424d527652fd0825c9d94b741317a82629504a56a0949d41293682412ceca5aa038d940719280e2c501c50a036d93b295e7e22f4fc3529f869d3f0d267f52e4fc3429f86833f097a7e1294fc05d9d94ad3ea9727d51e4eca539d94773e0d6a7c1ab4f81259d94733b253e7ae2f4f5c569eb08b3b25367a52e4ec94b9e5ad13cb5827942e4ec9479e18a13c2532784264f02549d92873b213e76e2f4edc569db28b3b213676423800a379d74a936ed7e755aa4dbb5b9d34d936ed5e745aa4dbb539ce49d39c9326dda2ce4a599c94a3392926724a2cdba5e9c44a338892671120ce215d9b74ad378d6a6f1ab4de25e9bc4b537895a6f1294de2459b747d370d166e12d4dc2529b724a0028ce551afcaa35b9b30d92a8d5e6bd1c4d7a349af0692a8d4e6b4a24aa34f9ab8b92a8d2e551a3cd234e9a468534897669128cd205d95468b344d726722a4ce23899c46933cd126709a4ce0349546872a897e65ca54cb94699708b2a89765512dcaa2579908bd3211766412f4c805d9544ab2a894e630a24c604495449f310db2624224c435c954497302d7a605aecc0b529814ab30291a60412caa24997f4b92a891e5e9aecbd24e97a4852f417655122cbc25c9766a92ec49255121cb9b5c9736a92a88fe5a1b24b43589686a92d09b25a1324b60449684b92d40925a12c4b42549544772c11625822a4b04509604c92c09625812a4b014c95446f2b69b256d324ada5c95b4a92a88ce55027caa04795569b2aa93655520caa04500129f24117e5452249045b94e4d929c1b24822bca4564948691290d12521224a40449208a7240d7e5151a49035b9434d9240d5e481a9c9fa4493f289240d3e4f49a49034b939ad12735824e4ae49034793646926c4d2481a1c99b4593328d24097a480ab495b5a92b6ad2569364ad20c95a3d92b46b24051a499ad49335692649524c91a4809f490b4a92168d24296a4852b490136001297154d7e46d24c8da4591b08b154d764663645535b9154d922a982454364553579116b92229424442e4884648aa6a721d1b22a9a7c85c6c90b269154d2e419ae48316c90749920c1b22a9a3c80b6c9014712028d24041a4553438aa4bf1fad163f422c5525d8fb6d915496e3ddb647bb608f70d915495e3cda8479a5c8f30b91e4d922a929c77a468ef04b1549463b63645524f8e88bd1d11763a128c740458aa49b1c6db238db0471a548e324915492e37d2e46fa508df2d915491e35d2f46ba4e8d74851ae90635caf46b9528d70bb1549163513646a25c8aa48719cdb2339b246726c8ce4c119c4d22a91fc6346c8c66a918c9b2319324632608c64b918c9522a91dc6046c8c08d1181182305a04602548aa46f16d1b22d9b645b3608b64d91741722d93245b25c8b64a916c4922a919c5514f8b146b1625362c4a2c5514e8aa0bf158d562b12cc562558aa0bb15415c004a3c5425486a8bf14c5121aa2dc5196c8a30d90d515e276b244eb4889d68913a9122742243545389b4a90d4d7e2649a43535b8972d90d4d5e2551a4353538932890d4d3e2449a43534b88cad11195822312e44615c86a68f1144d21a9a1c4395e8872b90d495a20d2ec41a5588328d0d457a1e9af44023487a6a50f49361e920c3d23d87a46b0f455a1a8a3439b5e8736a50e6d2a1cda3439a4a87348d0d44fa1ada543804c86b68d0d697a1ad29435a4a86b48d0d44d8004a1c33a4986748b078d7a1912ec3225183c6ad0c4d520f12fc2fa5485f48907896e171b642e16c83c4af0b29521652241e25385569d0aa96a1552b41e24584c6b5098d5a1312f42802484c4b509895a1312942624583c47308b17a1162d422c568458a508a96a1152b41e2358418a9082db2105b241e15f83d8d907ad720f5aa41e15700127f07495200a2fc1ba6c8370d900515e0d12a41a1548026bf0644d2009adc17c6c82f2d9004d5e0b11a4161348026a70548d2009a5c1425c80268f04893609122c1215e8024ad036d760842e40db5581b4bb03695606d24c0da4581b28d00457a04da6c0c05c81368b02697604d28c09a4d81348b00455a008a3405b4a80b68d01697a02d2d405a5680b4a50044fa02422401b5e8036b5006d5a00da9401a4a80348d0044d80049dba545f7f968cff2d15fe524bfca457f928cff2515fe422ba545e7f6ad8fecd71d2a2dbf92397f246afe40d5d2a2d3f726c7ee4c0fdc1b1d2a2bbeac5e7d56bcfaad75f552f3eaa5d7d54b8fcb171f95ae3eaa527d54a2faa941f84a83ea95e7d52bafb6d71f6d2e3ed95c7db2a0faa179f542ebea85c7d64b8fac941f54293a54567d16b8fa2941f442e3e7d647cf6b8e9514df25aebe4a397c946af924d9f241aba54527c58d0f8b181f14aa3a535f7be8b0f7d141ef8b63dfb487bf680f7c1b1d29abbdd4587ba8a8f74551d292fbda5687b4ac0f68971ed12a3da24474a4b6f631b1ec6303a52577a8ad0f51581ea12e3d604c7a84a8f54d41ea1223d412474a4a6e9493de7daf3cfb5a79f6acf3ed49e7d2f3cfa5279f06ae94935e75ae3a524b799ad0f33581e642e3a52477958a0f2a931e54263ca35474a486f14d79e449a3c535278a4bcf14969e292b3c602478a4a4f14095d2920bc3b4e787482e948f5e09ae3c1350782488f04491d291dbbf24c77e480efc571d291bbbaa5a77b4a0eea959dd51f3baa32775462eea539dd4a13a52357708d0ee1181dc5a03b835474a2beed3179da6293b4a3d76946aed2559da4a73a515a7638d8ec7191d8e2c3b1c507636d8e9455dd49a93a934e752692ebc971d49a13a93417524bcea4949d48a6bac35075228aea44b5d4da83aa230753288ea4495d28ab3a504f74c8bce99159d3124ba624574a09ae9411c0049bba41547266bee8c4d1c99adba146c7424d8e845b1c99abba01347266a6e76975ced2ab9da4973b48ae4c579cd92eb9b25173649ae6c915c98ab397b5a72f6ace5e979cbd2d397a5672f4a4e4c4f9c9daf393b5a72b0b8e4ed59c9da9393a5a7274ace4c4d800499b91a587234a8d5b17dc81243902446ad8b6e369b1c6d3038d96c71b0d8d5b15dc51a438a344714490e28911c50a238a0446ad8a6d5ad7dab5adb56b576ad6a6d5ad3dab5a5b56b476ad686d5a97dc19a2b832597064a2e0c115ab52f381b6c703248d5a96dbf1aeb7e3556fc48cdf88f5bf09337e0256ad4b4d5a95dbd22f37a35d6f4492dec971bd120b7a05d6ad4acde4971bc1b23781246ad4a6dccd75bb52e3733556e64badcc919b991eb7413c6e624cdcc095ab529356a4f6e26b8dc4491ab525b6b34d6d668adac979b741236b25a6d64acdac949b591eb6c13c6d624cdac095ab525356a476ca8bcd95169b442e3654566ca8a4d94d39b291cb6624c6ca462d94135ab52336424c6c66a8d8c491ab521b60b586c16a8d829b1b053235695f6bc6d8d78d81af12e35e2546ad2aed70d21ae1a235c2546ad29ed68d71ad1a835a2446ad28ed5a0bdab413b5725a6ae4a4d5c929ab41280092f6ab2a8cfd17daa4a233f45b6a46d8d48d81a90b635206c67e8aed3cd21a79a234f24469e288d3c1119fa29b4e25467e6becfcd6da653633f35767e6a6d2c9119f9a7b3f34b6934b8cfcd1d9f9a1b4812667e47cd18d15a312eb4625567e2bcd10d75a2126b4424567e2acd01179a022d34205c6808acd01149a011eb4023567e28ccfc4d800495b3d35867b098cf4d515822fb3b348677078cecd115822db3a0546706d8ce0d819c52c33806c5608aecd0d219b41e334344668490cd09119a0a23340445608a6ccc151581afb2d34565a48ccb4915968a332d14565a094cba4d19741a32d04665a08acb4111581af32bc6c657498ac0d6d9422cb29b44653288ca1145941233280255606b4c991b19323032606c5606aec6d1798d9af31b35d6366b8c8d1718d9a93222506364bcc6c9759052831b15e6362bac789718f12831e15c6360bcc6c1758d82e31bb5c6372b8c6c149581ab319c506334b8c631918c5262b035362a8b2c551458a92eb1604c62a48cc54095581a931404456069ec4d171581a5b0d45e622688c4451186a2931004461a4bcc3c0918692d30d25661a4a4c34095581a530b568616ac0c2c171581a3b0a0445f78bcbef1697de2cafbc5860d4b8c1a5718342e2fbc565f78a4bef1457de283044505f769cc0d1417dd272fba4d6038a0bee5397dca6afec585fd8a0bfa5317f4262fb84e5f709abee1317e22c2fc4505f7084ac0d197d2282fa24c5f28a8be4931581a1af73685ee6c0bdc5515812faf624c5604b6bd0d617a1a82f416c5604aebcc93158129af1b585e3288ac093d785262b024b5de690bbc57158123aee24c560486bacda1759b02eb3585d64b0bac951580afae6b6c5d36b8b9ad91735b02e6b585cd6a0b9a9b1735302b01575c86b0b90d21721242e424456029eb8b161716282e0b545c1690b82971705282b014756025eac04b95801fad835e5b06b4b72d716e5a82d83565b06a4b60d396c1a52d9c585b38a0b60d196c1a12d801e56007cb54d796a9ab2d5c585ab8a0b54d195801eabbb4f577696b4a971695282bbb4759f470b3e8d167c9c2cf93459f068aeed0d5dd27abba4b57748eb30531660a22cc014577486b2c4d15dd1fabba3b5928b0b251415dd1bac8014577466b1c1115dca7abb94b57728eaee50d5dc9fabb93b587098aee4dd5dc99ac1948583288aee13d600ae2c015057708eafa4e15f49a2bb83f57a298af45015dc1babb82f57703eac00f15801baba0445676bcaced695c1ae2b805c5676acaced4959da52b545856a8a0ad413159da32b392e56707cac00c958527ab0a4b5632b8ac291d58521ab003000124eabc5512922faae1444a48b6aaadb1555b02aaa6c5552d8aac1515543625245754f690a9ed1153d222a794454f08894914d534aa25235f54b468948d6d524b6252357547468948d4d514a225234f543468948d2d504ae25234753f468948d0d4d52d29aa5653549ca6a9094d49f29c02e535278a6c0f14d41f2522365296baa52d654c42e294b5552f068a52d454b42e294b455294b2a529454a524a5215e51669ea2cd2d4942e28b347520470a408d14809a290034516686a2c93d45925a8b24751b248a2c90d4591fa8b23b51646ea2c8cd290ae28535d50a69aa14d254442e28534550e470a1c0d1429a0a8525150a492a14905290ab279b4f4f3696a0697140d2828195c5030b89e6d1d3f91c27f2344fe2689fc0d13cda1a79a4f4fb2489e692d3cd23a79a434f347e9e68ed3cd1ba7a1244f34669485513b927a7724b4ee48e9dc90d290a626e45e4dc8b49d29413a42e26e4564e70689b9149371af26e35a4e30b89b8d593811c2700344dc6a49b89053711ca6e2314a428c98ad3d315a5a6aa5c4d54a09aa5713542e262b474d04709a08d13409a2680344c568698a93d31525a62a474cb24898a90d3151fa641244c547698a8dd31519a521444bd4bc97a9692f52b25ea524bd49497a9192f49325213e4b749e96e92d2dd23a5c1244b7486948061295a7a52b4b4b30b894ad1d2b91c2572344ae26895c0d1295a1a52a4f4a549694a91d29521a52a3f4a547694a8dd29519a52014001246862d7d0c5aba5004443169e862d1d265a724ca5d4994a29325752642f218b454314be86296d0c52ba18a5349308886293d245ae218a4b48c6bc918d492312324612543149286291d219aea4324e48648490c5750c522a4225c47e6a89049111f92224024447e2488fc0910c521a3ab584756a88ea9b11d53223aa5c4754b08ea9511d412218a3b4678d08cf18119e2c23815c4678a88dc4d119e28233b544674b08d4d0119d2a2341444670988628dd0c4afa31a5546308c8625750c4aba2fa4545f2bc8625551742221894f45b2b886251d155aea2aa5d4574888aa945154a72189454448d08891811122c227a5c44f4a08891511311c2262344448a0894d01111aa2221644476808885511142222204c43126e87cd610f9aa21f25c43e4b087c9510c497a193584326a88749110c9a82192584324a88645510cca42199444330888640f10c49380084f41e6be85c4d1079ada1616c41e6ae855191079a9a1325d4264aa84c119078af20f0564226b4844d590781f20fa5a41f4ac83c0d8004259dfb5f419492832915064a29dfb5d3bf6ae77ed3d051ae20a06c3bf68e77e97d041a2a081453bf4ba81cdb0efd2da05b6c40b2d877e95d0252e2043643bf4a680a919014929dfa514038d877e93cffdb61ffb603ff04877e92cfed2e1fda503fb0d877e91cfe5361dfa433f18d87e29b0fd4ae1f8a643f14c07e2970fc52a1dfa3b3eb8d87d71a0fae301f5c583eb8a077e8dcefcaf9f33453e64927cc914efcae9df9573bf29e7c4974efca69ef95c3df0d877e51cf69269ed15e3da29c7b4178efca29e846c3d08d07a1180f422c1e84503d06d87a05b0f45a01e81543bf26e7949b0f35ae1e52643ca4c07945b0efc979e2b6c3c56d078ad80f141e1df9273bf09e7808d4f00269e00453bf09c00211cef4aa1d535f3bb068754d6cee4361d53573b68c876c4d0ea9a99d985e3b30b8754558ec4231d505e3ae6bc75cd48ea81f1d5a5e3ab4a47540d8004219d32493a648a74c514d09af1d0a5d3a14a2742574e842f1a135639d6d873ad90e75aa1a125f3994a8732910e64121a125b3946d8728d70e51aa1ca06c3424ae724910d09299c535a38a6ac714978e292d1c525638a4a4714494d091c9c145e3828b4705158e0a291c125a3824ac704534d091a9c03543422be6f91b0df1b61be06c3422ae6ec93cdd9259bc05c37648e6ec90cd089c1b4c5e3698b46e2970dc5281b4c563698a46d2934db12e1b62543694826d2578da4ab1a113535269e6a4d2cd892e1b115c3622a06c4170d49a39a934335229e6ba4d0d740a1a914b35228e6a450cd489f9a913b3570986a44dcd4cae1a99543530286a44ccd089a1a724834e48869c510d08979a4b48349688692510d241e1a112734368c686958d0d231a185d3430aa6841780041f99f95433f0a8610d7ccf41a18435b33a8d86741b0c21ab99b35433626866c0d0c21a999a05e3082ac656974cad2c995a5532f488656944cad24995a4532b08c610178ca422190a4f32149664291cc8d2219192432304864290cc842318405c31a4ba634944c692698d24931a48a634904c202b18a24f31449662cd70c512398a2433080a861c978c392d18725630f24861c948c201f184b5e3096b4612d58c25a9184036001076604d18c092498124530228a604118b7e2f17db5e2fb4ba5f6944becae97d85e2fb0b85bf158be22a17c0542df4be5ea950bd52216fa5b2f38d85be95cbc12a1780242df4a65db150bb42a16f95f2ea8d85d4db0b7cab9742542df25e5cad60b941e16f9272e069c5c0978b80269700452df0ac0020dcb742a15335f2da2685b40d0a99ad96b46c2d62d85ac1b0a99ab969b542d306854cd4cb40231680442a62bc59a924b352295305e2c94ba592944b24271530562c06bc580d68b01ab1603522c04bc580968b012b1602522a607c57293caf41215ca4b2b948e574910ae52195303c2af6bc55ed68ad4ae157b562af6a455e978abd2d157a562af4a454c0d8a9d27953a4b2a96b8552570aa42e153a472a748654c0d000419951a582a34a83ff17ca793615012429e4c053c1b07fe2b8ffb5f1ff6b63fed5c7fda98ffb4b29704c3fed287fda394a34e1ff68c3fe97ca2dae94805c28b6aa516d14a2d2c945a5128b28a3fe978a21b61440241ff4b6502d28a05a3140a4628147a502494a04130ffa5a1ff4ae4e91789d1ae93a34d27b0b84e8d149e41213a2492744824e88e89d11b13a15d1ff4ac4e49709b1b213825426c4a84dc9509b0921360241ff4a64ac9749592692b2462674b84ac9149592213224425647a4c29309852212b12a25c2b84b8530970a212e13c25624c4ac4949589212b9442570284ac0987fd2912a0241ff4964989789312d12625624f248498948930929260261ff494494d207fd2391f45e23e8b447d1589149a11f4522430b847cd588f9a712002423e47247c5347fd2311b3582366a846c9b08d93211b2582364a846c1507fcaf915b6c22b6c04569b08c522115a6022b4b845c9008ad2a11614422b0d83fe55c87dae10fb5021f68843e9708912e11225421f4a04448c087d2211013421f0b83fe51c7fc9f8ff93721b0483fe4bc7fc93905b5e20b6b442cd7082dab105b5220b69442316084628105b4620b2ac41c50082ca310592e20b07c3fe494819ac1033542064d840c9907fc2f90036c2006c0400970805201002541ff0ae0020bc7f4aa0f635f1ec6b63f45b07b1ab8fc4641ec6a63e8d687d1ab0fa0261ec27c3e29747c52a8f605e1ee49a3dc9147b02b0f60360010563d0d607a4a60f435414b8be3c8db0791b00f206c14b8ae296d7c76da28eda461db48a3b65147749a0ed8461db08a296d78762360ec24c14b6b63aa918754928a5b5a1d28d83a45b052dab8df45e1be6bc37cd746f9ae0df3521be4bc37c9747212e0e42501be2bc37c5746f8ae0e1b5c1c36a037c548701280e00501be0bc37c17452dab0de25c1ba8c837493052da98da25d1b448c3688f86d1190da12514b6a4296d2c6ae2f0d5a5e1af0483569686ad2b0d5a521ab24a296d2852da38d045e1a08b434a5706942e0d04561a08a4340d38680a68d004e14b68c338da0671b00ce05414b4be33493052d2d8cb3581966a032c1b052d2b8ca24c14b4a629692c641ad0c835614b49431ad206342e0a5a4718769c30e96861d2b0c3a3918709c2969185fdb60bfb6417f6b0304d705fdaa0bfa5817f4a829657c5e1b60bc3601786b82f0d505e1360bc26014b2ae2e0d705c1a80b83481704b82e09405c5180b824414b28e2964fc5992f0b325a1664ac2cc948599250b32461662bc2cc51852c9e8a593714b25e2c24f0584260a592715a6d02b4d80569ac0ad25815b4802b495052c2f8a8b6c1576b82a2d90545b00a8b581516a02a29b0545300a585714b05e298928531230a601514b05c00209c5242a096b5f14726825ad6c51436096b571428c82844d04b5a989f83e13f07825a4d84ed2c89da5113b49225a1784d52e89aa551354a226a9244d52089685612e4bc25c9684b92b09824412e4a425c0984b41f00082312b2a818b17c4a0b609406c0c58ae248950490aa0920540c56be2444d0315ad88f96c11f0d818ad5c4749a062b5311b26818ad2c45d2e08b95c1170b818ad1c445a2888a5d1114aa2229244452286295e10b6ba21697442d28885a4d10b48a18a55841527882a4b1070b820a91c4152186294c0f88bc1f11683e22b07fa380ff4681f11483e1af07c3560f849a1f09043e11c87c2350c528c1c2d3c385a587a05c0e168e1e08e03c11a0780340e16861da5103b422070a4f0e14961c291c38521870a3f0e14761c716038e2807194c0e30981c28dc385198629440d86b41b0d583612f06c25a0d84ac1b09483612506c2460c527c198d78331ad0663560cc6a4198d283422c0684500cc68c1989683312b06603e0c526c18cd28319a30631260c606c18c0983141f00081f0c30a8116d7c3009a06003408b6b617a9b02f436045b570b94681724d02e41a045b530b707c1164d82d12485a24508b0bc1629742c5288458560a56bc14ad68295ab0561240a56a414a9782952d052a560a748814a9482941304583e09b49e14409026d2584da4709d48813a4902741204da4309b04c1160f0249af04935a0926ac124d482492f04925a0924ac12494822c1b04624f08c49611c5702312384624308b06800206c2252a01dc5f0864d810c1b00ee2b841a540832a8076d7c2011a04003403b6b60fc9b00edab83da3407b068076d4c1e11a03c03403b6960ea9701d4ae01db4706e68a0dc9241b92283714606f0680dc1180ed2f03435d0684ba0d09441a0af03405e03b4ac0bb1781762d03125c0624a00c41701762b02ec5205d49a0ba9041742701da460524bc0a49681492b02ba440572480a49481492502924605224c0a40980ed1f0280440416bc082d6812dae02595c04b0b8082d58105a9020b4a0458b008b14011426020b4604127c0820f81041e01da3603c4940789180f09701e03e03b06c00205c0e0aa01c0540026be06c0d0009ad81926c0322d80641b0009ab817a3402f068004d4c0b01301602400227c04a9740952c812a550254a204a9240952280105e02308803c93c0792580f24701f24803c90c0082e00ba5d0174a202e93405d2480ba4501748200415803d27807a4b0116b80225700442e007a4700f4860041500292f00525a00a4ac0149480081f001b5e0036b400cd7000dab001b5200305c0040d80040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 3260 bds_3 (dagTraceF m_3 s_3 8 f_3) (cur_3 0) s_3 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_0 : treeBlockF 0 32 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_1 : treeBlockF 32 64 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_2 : treeBlockF 64 96 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_3 : treeBlockF 96 128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_4 : treeBlockF 128 160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_5 : treeBlockF 160 192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_6 : treeBlockF 192 224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_7 : treeBlockF 224 256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_8 : treeBlockF 256 288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_9 : treeBlockF 288 320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_10 : treeBlockF 320 352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_11 : treeBlockF 352 384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_12 : treeBlockF 384 416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_13 : treeBlockF 416 448 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_14 : treeBlockF 448 480 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_15 : treeBlockF 480 512 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_16 : treeBlockF 512 544 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_17 : treeBlockF 544 576 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_18 : treeBlockF 576 608 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_19 : treeBlockF 608 640 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_20 : treeBlockF 640 672 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_21 : treeBlockF 672 704 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_22 : treeBlockF 704 736 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_23 : treeBlockF 736 768 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_24 : treeBlockF 768 800 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_25 : treeBlockF 800 832 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_26 : treeBlockF 832 864 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_27 : treeBlockF 864 896 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_28 : treeBlockF 896 928 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_29 : treeBlockF 928 960 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_30 : treeBlockF 960 992 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_101 : treeBlockF 3232 3260 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
theorem nj_3_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_3_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_3_1 h1 h2)
theorem nj_3_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_1 (fun _ h1 h2 => treeBlockF_at nb_3_2 h1 h2)
theorem nj_3_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_2 (fun _ h1 h2 => treeBlockF_at nb_3_3 h1 h2)
theorem nj_3_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_3 (fun _ h1 h2 => treeBlockF_at nb_3_4 h1 h2)
theorem nj_3_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_4 (fun _ h1 h2 => treeBlockF_at nb_3_5 h1 h2)
theorem nj_3_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_5 (fun _ h1 h2 => treeBlockF_at nb_3_6 h1 h2)
theorem nj_3_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_6 (fun _ h1 h2 => treeBlockF_at nb_3_7 h1 h2)
theorem nj_3_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_7 (fun _ h1 h2 => treeBlockF_at nb_3_8 h1 h2)
theorem nj_3_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_8 (fun _ h1 h2 => treeBlockF_at nb_3_9 h1 h2)
theorem nj_3_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_9 (fun _ h1 h2 => treeBlockF_at nb_3_10 h1 h2)
theorem nj_3_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_10 (fun _ h1 h2 => treeBlockF_at nb_3_11 h1 h2)
theorem nj_3_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_11 (fun _ h1 h2 => treeBlockF_at nb_3_12 h1 h2)
theorem nj_3_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_12 (fun _ h1 h2 => treeBlockF_at nb_3_13 h1 h2)
theorem nj_3_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_13 (fun _ h1 h2 => treeBlockF_at nb_3_14 h1 h2)
theorem nj_3_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_14 (fun _ h1 h2 => treeBlockF_at nb_3_15 h1 h2)
theorem nj_3_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_15 (fun _ h1 h2 => treeBlockF_at nb_3_16 h1 h2)
theorem nj_3_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_16 (fun _ h1 h2 => treeBlockF_at nb_3_17 h1 h2)
theorem nj_3_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_17 (fun _ h1 h2 => treeBlockF_at nb_3_18 h1 h2)
theorem nj_3_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_18 (fun _ h1 h2 => treeBlockF_at nb_3_19 h1 h2)
theorem nj_3_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_19 (fun _ h1 h2 => treeBlockF_at nb_3_20 h1 h2)
theorem nj_3_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_20 (fun _ h1 h2 => treeBlockF_at nb_3_21 h1 h2)
theorem nj_3_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_21 (fun _ h1 h2 => treeBlockF_at nb_3_22 h1 h2)
theorem nj_3_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_22 (fun _ h1 h2 => treeBlockF_at nb_3_23 h1 h2)
theorem nj_3_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_23 (fun _ h1 h2 => treeBlockF_at nb_3_24 h1 h2)
theorem nj_3_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_24 (fun _ h1 h2 => treeBlockF_at nb_3_25 h1 h2)
theorem nj_3_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_25 (fun _ h1 h2 => treeBlockF_at nb_3_26 h1 h2)
theorem nj_3_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_26 (fun _ h1 h2 => treeBlockF_at nb_3_27 h1 h2)
theorem nj_3_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_27 (fun _ h1 h2 => treeBlockF_at nb_3_28 h1 h2)
theorem nj_3_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_28 (fun _ h1 h2 => treeBlockF_at nb_3_29 h1 h2)
theorem nj_3_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_29 (fun _ h1 h2 => treeBlockF_at nb_3_30 h1 h2)
theorem nj_3_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_30 (fun _ h1 h2 => treeBlockF_at nb_3_31 h1 h2)
theorem nj_3_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_31 (fun _ h1 h2 => treeBlockF_at nb_3_32 h1 h2)
theorem nj_3_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_32 (fun _ h1 h2 => treeBlockF_at nb_3_33 h1 h2)
theorem nj_3_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_33 (fun _ h1 h2 => treeBlockF_at nb_3_34 h1 h2)
theorem nj_3_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_34 (fun _ h1 h2 => treeBlockF_at nb_3_35 h1 h2)
theorem nj_3_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_35 (fun _ h1 h2 => treeBlockF_at nb_3_36 h1 h2)
theorem nj_3_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_36 (fun _ h1 h2 => treeBlockF_at nb_3_37 h1 h2)
theorem nj_3_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_37 (fun _ h1 h2 => treeBlockF_at nb_3_38 h1 h2)
theorem nj_3_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_38 (fun _ h1 h2 => treeBlockF_at nb_3_39 h1 h2)
theorem nj_3_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_39 (fun _ h1 h2 => treeBlockF_at nb_3_40 h1 h2)
theorem nj_3_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_40 (fun _ h1 h2 => treeBlockF_at nb_3_41 h1 h2)
theorem nj_3_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_41 (fun _ h1 h2 => treeBlockF_at nb_3_42 h1 h2)
theorem nj_3_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_42 (fun _ h1 h2 => treeBlockF_at nb_3_43 h1 h2)
theorem nj_3_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_43 (fun _ h1 h2 => treeBlockF_at nb_3_44 h1 h2)
theorem nj_3_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_44 (fun _ h1 h2 => treeBlockF_at nb_3_45 h1 h2)
theorem nj_3_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_45 (fun _ h1 h2 => treeBlockF_at nb_3_46 h1 h2)
theorem nj_3_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_46 (fun _ h1 h2 => treeBlockF_at nb_3_47 h1 h2)
theorem nj_3_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_47 (fun _ h1 h2 => treeBlockF_at nb_3_48 h1 h2)
theorem nj_3_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_48 (fun _ h1 h2 => treeBlockF_at nb_3_49 h1 h2)
theorem nj_3_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_49 (fun _ h1 h2 => treeBlockF_at nb_3_50 h1 h2)
theorem nj_3_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_50 (fun _ h1 h2 => treeBlockF_at nb_3_51 h1 h2)
theorem nj_3_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_51 (fun _ h1 h2 => treeBlockF_at nb_3_52 h1 h2)
theorem nj_3_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_52 (fun _ h1 h2 => treeBlockF_at nb_3_53 h1 h2)
theorem nj_3_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_53 (fun _ h1 h2 => treeBlockF_at nb_3_54 h1 h2)
theorem nj_3_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_54 (fun _ h1 h2 => treeBlockF_at nb_3_55 h1 h2)
theorem nj_3_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_55 (fun _ h1 h2 => treeBlockF_at nb_3_56 h1 h2)
theorem nj_3_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_56 (fun _ h1 h2 => treeBlockF_at nb_3_57 h1 h2)
theorem nj_3_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_57 (fun _ h1 h2 => treeBlockF_at nb_3_58 h1 h2)
theorem nj_3_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_58 (fun _ h1 h2 => treeBlockF_at nb_3_59 h1 h2)
theorem nj_3_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_59 (fun _ h1 h2 => treeBlockF_at nb_3_60 h1 h2)
theorem nj_3_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_60 (fun _ h1 h2 => treeBlockF_at nb_3_61 h1 h2)
theorem nj_3_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_61 (fun _ h1 h2 => treeBlockF_at nb_3_62 h1 h2)
theorem nj_3_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_62 (fun _ h1 h2 => treeBlockF_at nb_3_63 h1 h2)
theorem nj_3_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_63 (fun _ h1 h2 => treeBlockF_at nb_3_64 h1 h2)
theorem nj_3_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_64 (fun _ h1 h2 => treeBlockF_at nb_3_65 h1 h2)
theorem nj_3_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_65 (fun _ h1 h2 => treeBlockF_at nb_3_66 h1 h2)
theorem nj_3_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_66 (fun _ h1 h2 => treeBlockF_at nb_3_67 h1 h2)
theorem nj_3_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_67 (fun _ h1 h2 => treeBlockF_at nb_3_68 h1 h2)
theorem nj_3_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_68 (fun _ h1 h2 => treeBlockF_at nb_3_69 h1 h2)
theorem nj_3_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_69 (fun _ h1 h2 => treeBlockF_at nb_3_70 h1 h2)
theorem nj_3_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_70 (fun _ h1 h2 => treeBlockF_at nb_3_71 h1 h2)
theorem nj_3_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_71 (fun _ h1 h2 => treeBlockF_at nb_3_72 h1 h2)
theorem nj_3_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_72 (fun _ h1 h2 => treeBlockF_at nb_3_73 h1 h2)
theorem nj_3_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_73 (fun _ h1 h2 => treeBlockF_at nb_3_74 h1 h2)
theorem nj_3_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_74 (fun _ h1 h2 => treeBlockF_at nb_3_75 h1 h2)
theorem nj_3_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_75 (fun _ h1 h2 => treeBlockF_at nb_3_76 h1 h2)
theorem nj_3_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_76 (fun _ h1 h2 => treeBlockF_at nb_3_77 h1 h2)
theorem nj_3_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_77 (fun _ h1 h2 => treeBlockF_at nb_3_78 h1 h2)
theorem nj_3_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_78 (fun _ h1 h2 => treeBlockF_at nb_3_79 h1 h2)
theorem nj_3_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_79 (fun _ h1 h2 => treeBlockF_at nb_3_80 h1 h2)
theorem nj_3_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_80 (fun _ h1 h2 => treeBlockF_at nb_3_81 h1 h2)
theorem nj_3_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_81 (fun _ h1 h2 => treeBlockF_at nb_3_82 h1 h2)
theorem nj_3_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_82 (fun _ h1 h2 => treeBlockF_at nb_3_83 h1 h2)
theorem nj_3_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_83 (fun _ h1 h2 => treeBlockF_at nb_3_84 h1 h2)
theorem nj_3_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_84 (fun _ h1 h2 => treeBlockF_at nb_3_85 h1 h2)
theorem nj_3_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_85 (fun _ h1 h2 => treeBlockF_at nb_3_86 h1 h2)
theorem nj_3_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_86 (fun _ h1 h2 => treeBlockF_at nb_3_87 h1 h2)
theorem nj_3_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_87 (fun _ h1 h2 => treeBlockF_at nb_3_88 h1 h2)
theorem nj_3_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_88 (fun _ h1 h2 => treeBlockF_at nb_3_89 h1 h2)
theorem nj_3_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_89 (fun _ h1 h2 => treeBlockF_at nb_3_90 h1 h2)
theorem nj_3_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_90 (fun _ h1 h2 => treeBlockF_at nb_3_91 h1 h2)
theorem nj_3_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_91 (fun _ h1 h2 => treeBlockF_at nb_3_92 h1 h2)
theorem nj_3_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_92 (fun _ h1 h2 => treeBlockF_at nb_3_93 h1 h2)
theorem nj_3_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_93 (fun _ h1 h2 => treeBlockF_at nb_3_94 h1 h2)
theorem nj_3_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_94 (fun _ h1 h2 => treeBlockF_at nb_3_95 h1 h2)
theorem nj_3_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_95 (fun _ h1 h2 => treeBlockF_at nb_3_96 h1 h2)
theorem nj_3_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_96 (fun _ h1 h2 => treeBlockF_at nb_3_97 h1 h2)
theorem nj_3_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_97 (fun _ h1 h2 => treeBlockF_at nb_3_98 h1 h2)
theorem nj_3_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_98 (fun _ h1 h2 => treeBlockF_at nb_3_99 h1 h2)
theorem nj_3_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_99 (fun _ h1 h2 => treeBlockF_at nb_3_100 h1 h2)
theorem nj_3_101 : ∀ i, 0 ≤ i → i < 3260 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_100 (fun _ h1 h2 => treeBlockF_at nb_3_101 h1 h2)
theorem nc_3 : ∀ i, 0 ≤ i → i < 3260 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 3260 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := nj_3_101
theorem lb_3 : LowerBin m_3 s_3 g_3 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def g_4 : Nat := 0x111f175f113f37ff
def ep_4 : Nat := 0x2020a000000640000026c0000e0048002e00c8000e060a000c040011101200113032001110145011000400
theorem epk_4 : ep_4 = edgePack fullMask g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 9, g_3)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_4 : ∀ b ∈ bds_4, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 fullMask g_4 ep_4 0 bds_4 (dagTraceF fullMask rootStock 8 f_4) (cur_4 0) rootStock 8 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_4 ep_4 bds_4 0 (dagTraceF fullMask rootStock 8 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin fullMask rootStock g_4 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def wg : List Gate := [⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [14, 9]⟩]
theorem wfits : Monotone2 ⟨wg, 15⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 4005611520)) (10 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 4005611520) = g_4 by decide]
  exact lb_4

end PEqualNP.Outside.L_meta_123241

theorem PEqualNP.Outside.L_meta_123241 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123241.table2_from_lowerBin (4007717024 * 2 ^ 32 + 4005611520) 10 PEqualNP.Outside.L_meta_123241.root_lb PEqualNP.Outside.L_meta_123241.wg 15 rfl PEqualNP.Outside.L_meta_123241.wfits PEqualNP.Outside.L_meta_123241.weval
