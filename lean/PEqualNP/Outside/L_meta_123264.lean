import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123264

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

def m_0 : Nat := 0xf000f0000000000
def s_0 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_0 : Nat := 0x100070000000000
def ep_0 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_0 : ep_0 = edgePack 0xf000f0000000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_2 : Nat := 0xff00ff0000000000
def s_2 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_2 : Nat := 0x1100170000000000
def ep_2 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_2 : ep_2 = edgePack 0xff00ff0000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xff00ff0000ff00ff
def s_3 : List Nat := [0x5500550000550055, 0x3300330000330033, 0xf000f00000f000f, 0xff00ff, 0xff00000000ff]
def g_3 : Nat := 0x11001700005f00ff
def ep_3 : Nat := 0x600000000a0000000000000000000000600000a000011001200000000001100140000500000
theorem epk_3 : ep_3 = edgePack 0xff00ff0000ff00ff g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_1
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0xff00ff0000ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_3_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2009f068e228e008e008e008d028d008d008d008a06752a75007500750075007500750072065d2a5d005d005d005c025c005c005c005906422e15d900aa0001 0xf91c000a8d003c27000193400041c00540d00548bc02945a013a2b008d1480446bc02135a0101ab0074d4800169c000b4d001526800a92400548a002a4100151e800a8e400546a002a31000ca6800652400328a001941000c9e80064e400326a001931000426800212400108a00084100041e80020e400106a000831000cae006454002e470002a3400b09c00064d000107001503400d9a78068d2c03068e014343001527800a92c00548e002a4300151f800a8ec00546e002a33000ca7800652c00328e001943000c9f80064ec00326e001933000c9780064ac00324e001923000427800212c00108e00084300041f80020f400107600083700041a80020cc00105e00082b000413800208c00103e00081b00040b800204c01e470002a3400709c00064d000107000d0340091a78044d2c02068e00c343001527800a92c00548e002a4300151f800a8ec00546e002a33000ca7800652c00328e001943000c9f80064ec00326e001933000c9780064ac00324e001923000427800212c00108e00084300041f80020f400107600083700041a80020cc00105e00082b000413800208c00103e00081b00040b800204c0032b800815000311c000a8d000a27000193400041c00100d001469e00934b0039a3800cd0c00549e002a4b001523800a90c00547e002a3b00151b800a8cc00329e00194b000ca3800650c00327e00193b000c9b80064cc00325e00192e000c95800649c003246002922000427800212c00108e00084300041f80020f400107600083700041a80020cc00105e00082b000413800208c00103e00081d00040d800205c00102a000813037a2f81b516c0d48ae0644530015af800ad6c0056ae002b530015a7800ad2c00568e002b43000d2f800696c0034ae001a53000d27800692c00348e001a43000d1f80068f8003476001a37000d19800a8c80012be00095b0004ab800254c00129e00094d0004a5800251c00128a00094300049f80024ec00126e00093300049780024b400125600092a000493800649800124a00085f02e02f00021740a80b800085b00042d000215c0920ac00085502002a000214c0010a400084f019827000213405609800084b000425000211c03808c000845009822000210c00108400083f00141f00020f401607800083b00041d00020dc00506c00083500101a00020cc00106400082f000c1700020b400103e00081e00040ed11cd3e8326973e13479179a1c7e093e37e49718a24789c121c4888fe0ea4770552377c5119bcbc53dda4296e5f1476f28a1b6cc4fd9c6276c9f1375d4899ada04bd64c256afe1274c7891a4d813d2260968a004742b8219d640fcd5607a69003b28101b8d300d46220662cc02f145015880c09c32804613d01f07d80d81c405c00202600001f 16 65535 7 127 11 2047 25 33554431
def cc_3_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60eb03581ac0ca364072018c1c606302e8cee27603b01d80ec07603b01a8c2ea1600a0450024112009004800c60408200004000 0x2d100b44f08e02a34ec4e01934b40d00b4802d4362380a8d35138064d00838900d3f45ef916bd456e914b935ee0d6b7356d0d480b4e02d342a4d0a9242a450a9042a3d0a8e42a350a8c4194d06524194506504193d064e41935064c4084d02124084502104083d020e40835020c6f2380a8d2e138064d00838b40d3234fc4d2f0347b0d0c2a4f0a92c2a470a90c2a3f0a8ec2a370a8cc194f0652c19470650c193f064ec1937064cc192f064ac19270648c084f0212c08470210c083f020f4083b020dc0835020cc082f020ac08270208c081f0206c08170204c0b44a05400b44988e02a34944e01934900d00b4802d40195c 13 8191 6 63 11 2047 18 262143
def cc_3_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3070819e927809e027809e027809e026066ea9b416d01a0568019c1670190364019005e18da83600d803600d023400d003400b8600b8000 0x16b803140062f00c5dc66bb88d6709aadf3515469b78d26e9a2b4341054ba0a964152a82a510549a0a924152282a41032ba065640caa819510329a065240ca281941010ba02164042a808510109a021240422808410107a020d6c11c02a34ae270064d0041c56034b669f68d2ec9a3d53430549e0a92c152382a430547e0a8ec151b82a330329e0652c0ca3819430327e064ec0c9b819330325e064ac0c93819230109e0212c0423808430107e020f4041d808370106a020cc04178082b0104e0208c040f8081b0102e0204c062a00b54a44700a8d00c9a24034016b8031400cae4e150984700a8d2589c0193401071080d0062f00c5da66bae0d6539aad1351a069b3cd2669a2ca341054ba0a964152a82a510549a0a924152282a41032ba065640caa819510329a065240ca2819410325c0a488042e80859010aa021440426808490108a02104041e808350103a020540cae46150884700a8d2189c0193401071080d241a7c734b8a68f04d0c152782a4b0548e0a90c151f82a3b0546e0a8cc0ca78194b0328e0650c0c9f8193b0326e064cc0c978192e032560649c0c91829220109e0212c0423808430107e020f4041d808370106a020cc04178082b0104e0208c040f8081d010360205c040a80813 14 16383 6 63 11 2047 19 524287
def cc_3_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8180818081807e8666b0660166006483648064805f8a5f8055152bd32a82258a24821f8a1e031d02170c1700140611060e060b06031002810280028002800005 0x7f15c7e1547d13c00934008187c0149a34f9934b983479334301a4f01a4b7424a01a4701a4601a4301a3f01a3b01a3701a339214f9014b8c147841438313f8113b801377b1330192f0292d0092b0192701925019230184f0084b01847008430183f0183d0083b0183701835008330182f0082b008290182700823008210181f0081b01817008130092402a3802a340292401a4601a457614d751450292d029250183d01835008290082101a5e792527824a01a4601a3e01a397723201a317423001956019550293a029360192e7312d0184d018450182e0182d0081900811f845ff645bf4457ee45302b5feb35b02b57e735302b4fe434b02b47e034301a5f01a5e01a5bd825a01a5701a5601a53d225201a4f01a4e01a4bc824a01a4701a4601a43bc24201a3f01a3e01a3b02a3a01a39b423801a3701a3601a339c23201a317a2300195f0195b7215a0195701956019530194f0194b01947019430193f0193b0293a0193701936019330092f0092e0092d0185f0085b01857008530184f0184d0084b0184701845008430183f0083b01837008330182f0182e0182d0181f0181e0081b0081900813018120081100c5400b486306c500642a05c0085870054008503f04c220441203c0a03400b5c00b446206c4f0643e05c210543804c008486e044008401103c090344e054080342802400c5000b5001a6c6c2606b06c0086827064008606105c4d0543d04c200441003c070346005c4c0543c04c1f0440f03c690344b0543b04c1e0440e03c05034350245605c420542d04c150440d02c0402400b5400b440f23802a3401934240346834802b446724801a4400948661445f06c4a0643a05c1d0543404c0084865044008400c03c0303400c5400b546023802a340193456034 16 65535 7 127 11 2047 20 1048575
def cc_3_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8050110de8403e11f00f807c03e01f00f806462c19600a04500280130468c2c21600b00502280140090410e0800400008000000 0xa02b93e55002924f01402ebd66d680bab5935202e9d62d280ba357b42774b403958071e8163a01c72058e0071b00e3501c68038c6b8af5695aa82ad4854a8ca75114aa128d3a508069f00d3d01a5c054b402950052601a4a01490069100c4d0188a030f4021c80c3500862010a4021080c1d00832030540208cda4801c892e8e0071a4b13895268010e2501a3b25802c9003912449e005348e0691ed7235a80165801ca8ea9222ca044934860291251218a245a548a299105121c9e00534008310a052089e00534 13 8191 6 63 10 1023 19 524287
def cc_3_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xce367027b13c09e04f027813c09e04918fd47032e2940ca003c51a10c046003001608b003881c00e007001880810208004000000 0xc113c02934c012c0092400818bf014c745ec545201a4d01a45c415ec315ac2156be1520194e0194dbd13e0293a029369d1320192e0092a00926019220184d018450181d008190181500811b823801a3402938b713400838b6034bb34fba34bb9347b534301a4f01a4b01a4701a4301a3f01a3b01a3701a330294f0294b02947029430293f0293b02937029330192f0092b01927019230184f0084b01847008430183f0183d0083b0183701835008330182f0082b01827008230181f0081b01817008139123801a34019348723801a34a915401934008388223801a34019347d23801a340193400838b003401a480294800924ab034ac35caa35001a50a9240a714ca614400924a501401a380092401a40 13 8191 6 63 11 2047 20 1048575
def cc_3_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00cc2cc0c44c21c208fa8e08c18c08a18a04df4a14a04624603e43e03c13a13a007a060060022020020001000000000 0x1a44de044dc23802a34c01380083801c58df459dd45101a5d01a550195601955db14ecc14ada146c3142d913e0293a02936ad1320192e0092a00926019220185d018550184d018450181d0081901815008110194401c50d7459d645101a5d7925a01a5601a550195e0195dd514eca14ad4146be142d313e0293a02936a41320192e7912d0092a009260192500924019220185d018550184d018450181d0081901815008110194401a44d0044ce24802a44c01480084801b5c00924d145ecf4527825a01a5601a4d01a45cd15ecc15acb156ca1520194601945c913e0293a02936a21320192e0092a00926019220184d018450181d00819018150081101944c604401b50 12 4095 5 31 11 2047 20 1048575
def cc_3_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xea01c61ee5534516800ce057452e805510aa013c327804d0492111c1208631206004bc09309250248048c08c8a18022e043c407010d0216080450001 0x2028a9002380151a3fc4e003268008387f01a41cd3e0c697033477e9a180a93c0549602a470152180a8fc0547602a370151980653c032960194700ca18064fc032760193700c998064bc032560192700c9180213c0109600847004218020fc0107a0083b0041b8020d4010660082f0041580209c010460081f0040d80205c010273b45f9ca2dcd915e628a602b5f015ad80ad5c056a602b4f015a580ad1c0568601a5f00d2d80695c034a601a4f00d2580691c0348601a3f00d1f0068ec0346e01a330151900257c012b600957004a980253c0129a0094b004a3802514012860093f0049d8024dc012660092f00c970024b40124e0092500491802488010bf2e05e0042d802168010af2b056004298021480109f1f04e00426c54130010960084a00423c201180108afc044004218021080107e0283e0041d8020e80106e02836004198020c80104e018260041280207c0103c0081d4d918006971f44b001a54651283449218e480bb2384d1183e4560032a8df2686b930006931ee49001a44619202e88e13246001a6c66134006991ea4c0b92384c1183cc8e12c460029384b09830048001020b82384b918378561a0290c61405f8982d84a128240f2348015a23749a1ac4c0cf25862928006931e249001a445f1202d48e126460f014800ca2002121de088019384891800a9216648001a3c7691c0068d15a460029487609c0064d003270872305289000a9216448001a3c7511c0068d148460e913800c9a0020e1d0068019384111800a9216248001a3c7311c0068d144460e513800c9a0064e0fa460b01304f09000a9215e48001a3c7191c0068d13a460e213800c9a0020e1c206801944 15 32767 7 127 11 2047 21 2097151
def cc_3_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xe407203883c01e007003801bc1d03bea9f00f417a03a0dd00cc7640b201900bc35e029183c41c00e006043000450200004000000 0x236681180348c1a246d1523447002a348c89c0064d001071170348f1a7c74d2e3868f163430152780a92c0548e02a430151f80a8ec0546e02a3300ca780652c0328e0194300c9f8064ec0326e0193300c978064ac0324e019230042780212c0108e008430041f8020f401076008370041a8020cc0105e0082b0041380208c0103e0081b0040b80204c0168802a5c89128006572188a800b448811c00a8d180270019341201a002d20016a10c340820a84288e005468ff13800c9a0020e1fc0691445e89a2d44515a1e8a50e35e869ad42cd5a126a400b4e005a680a9340549202a450152080a8f40547202a3501518806534032920194500ca08064f4032720193500c988021340109200845004208020f4010720083500418c08d020268002a5c82928006572082a102240 13 8191 6 63 11 2047 21 2097151
def cc_3_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xea3b373e680ca0693031a1a300c58183110209fc13e827a06dc31b8037005434a8014811a1e34006604cc019802c0e5604ac01501280450008830022 0x53cd68056ad4e25a00d2b0068f40547401a3600d1a8068d29a2bd4c15aa48ab51854a8a29d4414aa18a35005080327c0193d00c9700a4b40309a018450041c8020c401052008219f80b006057228bf8f45bc6a2be2114c056bf8535b015abe08d4c0569f7f34b015a3df0d0c034be01a5bbd12d00695c034ac01a5300d2780692c0348e01a4300d1f8068ec0547401a3700d1b0068cc032be0195e00caddd0568032ae0195600ca9db45480329e0194e00ca5d7c5280328e0194600ca1d405080327e0193e00c9d80a4e80326e0193600c99cf84c80125e0092e0049680617c010b6018570042980613c0309a0084b00c23806114010860183f0041d8060dc010660082b00c150020a40304e01826004118020840302e0181600c0a802d22280b8008589e02a002142540990e044005a24a41721a0a92404c004244e81100108104044005a80069b2704c13706c00434444190010c12804c8582249c132140891904c7f82245c131fc08800b446009c0900d26a69002b449a12400691001291331449302e424152400980084899022002100018bc00c5d8a1a6cc0d265e68b203410152e80a9540549a02a490152280a904032ba0195500ca68065240328a019410042c8021440109a00849004228021040107a008356009c0900d0018bc00c5d969aec90d66226ab2c3510152e80a964054aa02a510152680a914032ba0195900caa8065440329a0194500c9700a488010ba008590042a80214401092008410041e8020d40103a00815005a248d15001689272380151a4644e00326917034005a44600d0016a1233409091c00a8d180270019340041c0900d2548bd2945a9422b49914a4a6bd2435a911ab480d480169c00b4d0152680a9240548a02a410151e80a8e40546a02a3100ca68065240328a0194100c9e8064e40326a01931004268021240108a008410041e8020e40106a00831 15 32767 7 127 11 2047 21 2097151
def cc_3_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0198701e00c01802f0da2b41492904e29c12891a1e2344588b016028240880100146280500a014028021802 0xac822560550032895d044ac81a006d42b06815613c0149a0d44b17e02800924a900a5480b0010395e45eae2290069340348b5b15ead0ad55c55aaa2a40194e00ca6d504f80527402936a00990064baa625a0184d00c22d440580302a01a3400c9a00a8d00524801a48014a42ac0d2966b94a350a40a651c5114a0294215ca08aa278050034680081c 11 2047 5 31 11 2047 21 2097151
def cc_3_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1dc0d06ce19d99c09c09c09a19817527217207207207016e14744414404023e13e03833803233013003002e12c1016 0x2492fc47001a3400c9e5f44e0032694013000c2a006978034ba01a55b99295a49280348c01a3ea7119006558032aa0293a0149b5cc4b4012540092600c928024900309a0184500c130060940303400819bd80b002044012480081c00d2e806954032ac01955bc8a759452af028d5a142bb89f00a4e80526d4c13200c975d84b40309a01845ba80b00605401248009240040e006976e64b401a5600d2a806578032bb7214eb18a55c451aaa2857013e0149d00a4da8c2640192eb78968061340308b6e01600c0a806510034896b044128925a09200548825148b309e00a4d05025801b5c00492002072d88bd6a452b492d0069580349a01a45b38af59456ac82ad6315200ca3006516c427c0293a0149b5104c80325d6112d00c26806116c002c01815 12 4095 5 31 11 2047 21 2097151
def cc_3_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc85590032006400c6058c031806300c00d24b8e6c9c0138006020c0016042c005010a0013812700480c6060b8117001c243408680070c0c041800006 0x694d3da434b68cd1d9f34300a93c02a4b00a91c02a4300a8fc02a3b00a8dc02a3300653c0194b00651c019430064fc0193b0064dc019330064bc0192b00649c0192300213c0084b00211c008430020fc0083d0020ec008370020d4008330020bc0082b00209c0082300207c0081b00205c0081300a9719b2506648e002a346604e0019340020e197034674d3d9c34b668d1d9634300a93c02a4b00a91c02a4300a8fc02a3b00a8dc02a3300653c0194b00651c019430064fc0193b0064dc019330064bc0192b0064a40192700648c0192100213c0084b00211c008430020fc0083d0020ec008370020d4008330020bc0082d0020ac008270020940082300207c0081b00205c0081380517dff45b7f115df645300ad7c02b5b00ad5c02b5300ad3c02b4b00ad1c02b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068e401a370068cc01a3100257c0095b00255c0095300253c0094d00252c00947002514009430024fc0093d0024ec0093a0024dc029360024d40092f0024ac0092700248c0085f7b81780085d7981700085b0021680085776c15800855748150008530021480084f7141380084d6f41300084b002128008476bc11800845698110008430021080083f00a0f80083d0020bc0182e0020b59e02c0020ac0082a00209c018260020959502400208c0082200207c0081e0020740092464c96001a5400657192158006551631505b05215e140006531901480065115a1400065b1651680065918e1600024916b0485741000183c630d2002b4462c92001a445a85615c1500065318a148006511551400021218904400249002a4861c8e001a3400a5214f1400064f1861380064d14c130002491842380068d00193c60c4e0019345184c0009246048e001a340064f1801380064d144130 15 32767 7 127 11 2047 22 4194303
def cc_3_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9519aea6b01a816a01a416901a406319881620180260018005a18e223800e003800d823600d803600c0606a8180060018006001800600006 0x7048e005469c013800c9a0020e37e069c434fe19a5f08d1f7c68602a4f0152580a91c0548602a3f0151d80a8dc054660194f00ca580651c032860193f00c9d8064dc032660192f00c9580649c032460084f0042580211c010860083f0041e8020ec0106e00835004198020bc01056008270041180207c010360081700409802d13744a000b44dc11c00a8d36e270019341201a002d20016a002a5cd911c00a8d362270019340041c6a00d3788bdbb45adca2b6d914b6a6bdb435ad99ab6c0d480169c00b4d0152680a9240548a02a410151e80a8e40546a02a3100ca68065240328a0194100c9e8064e40326a01931004268021240108a008410041e8020e40106a008310152e6b09435447002a34d489c0064d001071a8034d71a7eb4d2f5668fa73430152780a92c0548e02a430151f80a8ec0546e02a3300ca780652c0328e0194300c9f8064ec0326e0193300c978064ac0324e019230042780212c0108e008430041f8020f401076008370041a8020cc0105e0082b0041380208c0103e0081b0040b80204f4447002a34d089c0064d001071a0034 14 16383 6 63 11 2047 21 2097151
def cc_3_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x95025408f199e867019c06701942650194065017c631b8c403004c003000c002a18a412900a012800a002218022000000000000000000000 0x1de2380151a7744e00326800838ea01a003178018bbe535de51acee4d57c66a3e234df09a4f7cd17b868202a5d0152c80a954054a202a4d0152480a914054820195d00cac806554032a20194d00ca4806514032820192900c90802174010b200855004288021340109200845004208020f40106a0082d0041280a973b04a1d62380151a7544e00326800838ea01a768d3fb2697d7347e99a180a93c0549602a470152180a8fc0547602a370151980653c032960194700ca18064fc032760193700c998064bc032560192900c9380648c032420084f0042580211c010860083f0041e8020ec0106e00835004198020bc0105a0082b00413802094010460081f0040d80205c0102600b44005a27388e005469cd13800c9a6fc0d00169000b50e411c00a8d38e270019340041c0900d3a28bdd045ae7a2b73114b966bdca35ae49ab718d480169c00b4d0152680a9240548a02a410151e80a8e40546a02a3100ca68065240328a0194100c9e8064e40326a01931004268021240108a008410041e8020e40106a00831 14 16383 6 63 11 2047 21 2097151
def cc_3_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0e6828e3220688020867c19d866641941650194065018055f057813a90e803a00e803a00e803a00d060aa8241090010504000c10300003 0x780153740699b02400628002d40056d9fe360fe8360021a3720c800860f982e77c1539e099b3044d1816668093bc0a9ce04cd90227200d34405999024f902e7741539a099b1044d08167e8093d00b9d4054df8266a01134003997014005aa002d1005469a113800c9a0900d3f669002b44fc92400691001291f8144f8836770193980b9b0054e3026002123ee08800840cf816658090018a800b540151a7c84e003269e8034005ae003140018bc00c5dfa9aefd0d67e66abf1351de1a6fc0d27de68bc63410152e80a964054aa02a510152680a9240548a02a4100cae806564032aa0195100ca68065240328a019410042e802164010aa00851004268021240108a008410041e8020d7d447002a34f489c0064d001071e8034f69a7fb0d2fd668fe73430152780a92c0548e02a430151f80a8ec0546e02a3300ca780652c0328e0194300c9f8064ec0326e0193300c978064ac0324e019230042780212c0108e008430041f8020f401076008370041a8020cc0105e0082b0041380208c0103e0081b0040b80204c018a800b540151a7904e00326824034005ae003140054b9e0250 14 16383 6 63 11 2047 21 2097151
def cc_3_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xba016e0edc05a82b5016a02d00da00ae0d580ab005600ab035602ac05501a30f46028c05082a10142028405080a1013619ad80c5316041828281000a 0x87896001a4800a9121c13c0024d219034868d721835000696002a5485c9221514084c4d21001484c512101448549521414c8485121113c0024d00081883c0520c13c0024d20915c8205520713c0024d0008188180522734f898d2e25347880d0c02a4f00a92e1f24a00a91c02a4600a90c02a3f00a8ec02a3700a8ce1d14f86c52e1614783850e0d13f82c4ee0a1378144cc0192f0064b40092b00a49c0292500a48c0284f00212c0284700210c0283f00a0f40083b00a0dc028350020cc0282f0020ac0082900a09c008230020840281f00206c0281700204e8745fa1516e834579f514c02b5f00ad7802b5b9d4d6802b5700ad5802b539bcd4802b4f00ad3802b4b994d2802b4700ad1802b43964d0802a5f00a96e5525a00a95c02a5600a94c02a4f00a92c02a4700a90c00a3f0028f800a3d00657e5215b00655e4e15300653e4b14b00651e471430064fc0293e0064f63f13c00a4ec029390064dc0193500a4cc029328a44c6041300064bc0192d00a4ac019270064940292300a17c0085b00a15c0085300a13c0284d00212c0284700a1140084300a0fc0283e00a0f40282f00a0b80082b0020a40082300a0880082100607c0081b00605c0081300315000b487d41b1e20646f01700085880815000850744131b50446940b19d024002d7000b447d01b1e1064740171b405472813000848800110008406900b19c024 15 32767 7 127 11 2047 22 4194303
def cc_3_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81e10ee0b643b205416905441a2050068013049804c024091c18c0c50628114082212bc9004022001000800400200100050c00a 0x38f001c6800d348711e0058d002a4908a3c00b1a46855002a48004288311e0058d002a4903a3c00b1a005490008511d0240072400552000a68558348d9ae46ad4002aa11a1408c8a646251000a685281400a9c0014d002a811615c8acaa0014d09e0291f35a00bab00397a3d4b400e568f12900393a3b49400e468e5210038f801c7a00e3c00b1d0038d801c6a00e3400b1947057a372b5199568c0a945e53a2e295169468a8a10034f801a7a0053a0029b0034d400a6800d32006970054b40189a00c450021c8010c40185a00429006128010840183a004190060a80104628490016448911c0058d223271111340021c4420d002c8c01645878a6c2e51401a5a00d2500a1e8050d40085200421 13 8191 6 63 10 1023 21 2097151
def cc_3_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x940250094023868e01d987505d4075018155f057815525501530548148291c14604f883d04f013a08c0a3000c003000c003000c002a1802a 0x9788f000a349744a0019240020a25c02499117a6245200ad3402b4598497a6025a97c95a5b25200a93802a4d00a8f800a3a0028d802a320064b65a1290064962a12100a1340284500a0b40082900a094008210028d002b5e960d4a5734a00ad1802a5600a95402a3e9588f40293e00a4e4029328f84c61f1300064b40192500a1340284500a0f80283d0020a4008210064b21c1300069323d2400068f25414c00a520029448dc5025313c00a4d00192c8444c0a50300069323c2409445300294800a512301409404f0029340020624f0140064b20c1300069323b2409345300294800a5122e1409304f0029340064b2071308e84c09e030006932392409285300294800a5122a1409244f0029340020624801490c8e002a340064e2421340020e241034918d3e4534b910d1e4034300a93c02a4b00a91c02a4300a8fc02a3b00a8dc02a3300653c0194b00651c019430064fc0193b0064dc019330064bc0092b00649c0192300613c0084b00611c008430060fc0183d0020ec018370060d4008330060bc0082b00609c0082300607c0081b00605c00813 14 16383 6 63 11 2047 22 4194303
def cc_3_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf26d30d01d00cc2cc0c44c21c208fa8e08c18c08a18a04df4a14a04624603e43e03c13a13a007a060060022020020001 0x27b2589b4922632409708c24102c8840827a3689ccd826c358988d4002b4ca08d2002b4496cd028124800a9127f1480065124013c8804c0008489f811002a4400ad127b0449788e2791380064d00083800b1627c4599e914402b5d00ad5402a5600a9567824e9a492a7724698090802a3e0028e800a3600a8c80192d9d84a4019258dc4840285d00a1540284d00a1140282d0020a40282500208402a4400b142744599cd14402b5d960d6802b5600ad5402a5e00a9767224e99c92a7124696c90802a3e9608f400a3a0028d802a350028d002a320064b6701290064963012100a1740285500a1340284500a0b40082900a0940082100a91002b449b41125e2489ac5200194400212002b5c0028d26e45e9b114a5735a00ad5802b4d00ad166a25e9a496a6825699c94802a4600a91402a3e0028e800a3600a8c80192d9984a4019258b84840284d00a1140282d0020a40282500208402a4498c11002b50 12 4095 5 31 11 2047 22 4194303
def cc_3_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60faa075406a80d207a4033035522aa015402a805481a40b48028c0d180a3014602703b92a21a242008008b0a16001c203800406040804080800002 0x29b454002d125e23800a8d29f1380064d024034002d2000b50a6cd0294250a3c8e002a34a644e0019340020e28d034a8d17aa245aa8115a9e452a74d7a9c35aa68d5a98352002d3800b4d00a93402a4900a91402a4100a8f402a3900a8d402a3100653401949006514019410064f4019390064d40193100213400849002114008410020f4008390020d400831a44d029034000a9729425000657293150a4450290454a3c8e002a34a384e0019340020e28d034a58d3e9534ba48d1e8c34300a93c02a4b00a91c02a4300a8fc02a3b00a8dc02a3300653c0194b00651c019430064fc0193b0064dc019330064bc0192b00649c0192300213c0084b00211c008430020fc0083d0020ec008370020d4008330020bc0082b00209c0082300207c0081b00205c00813b2917ec845bb1515ec045300ad7c02b5b00ad5c02b5300ad3c02b4b00ad1c02b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068e401a370068cc01a3100257c0095b00255c0095300253c0094d00252c00947002514009430024fc0293e0024f4009370024d4009330024c80092f0024ac0092700248c0085faf41780085b00216800857ae8158008530021480084fab81380084da901300084b00212800847a5c11800845a2c110008430021080083700a0d8008350020bc0182e0020ac0082a00209c0182600208c0082200207c0081e0020762813000ad728935800ad52673509b8d2264340a2096002a549184f2271309f0da27436000ad328634800ad12603409144f22613000adb26936800ad92843609104f2251309788c00192c88c4800082090c4f224130a004f223130 15 32767 7 127 11 2047 22 4194303
def cc_3_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60231a8c022826c79b006b05ac06b0190763058c0620580260016863888e003800dc13604d803600d803504b8704a810003040c0000c000 0x317800c5da8cd36bf349af8d16af34100a97402a5500a93402a4900a91402a410065740195500653401949006514019410021640085100213400849002114008410020f4008359788e02403400317800c5daf0d76b3359a80d56bb35100a97402a5900a95402a5100a93402a450065740195900655401951006534019450064a4019210021740085900215400851002124008410020f4008350020b400825002d12b2454002d12a923800a8d2b61380064d2a6034002d22a7034002d42b23409788e002a34ac04e0019340020e024034ae517ab845aadd15ab5452ad0d7ab335aac4d5aaf352002d3800b4d00a93402a4900a91402a4100a8f402a3900a8d402a3100653401949006514019410064f4019390064d40193100213400849002114008410020f4008390020d400831aa8d02a7034a9cd12aa454aa48e002a34aa04e0019340020e2a6034ab4d3eac34baacd1ea534300a93c02a4b00a91c02a4300a8fc02a3b00a8dc02a3300653c0194b00651c019430064fc0193b0064dc019330064bc0192b00649c0192300213c0084b00211c008430020fc0083d0020ec008370020d4008330020bc0082b00209c0082300207c0081b00205c00813002d1002a5c006572a1150 14 16383 6 63 11 2047 22 4194303
def cc_3_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb309620ac405880af053652680cd00911320064004506890312020c341018200f818b679601260c4a047c30f011d022a204c108820f04180c0060000 0x1c823cb7c4a00192497009000a34b6c092db13c0024b2e745eb9514802b4d00ad16e425eb8c96ae0256b7894802a4e00a93402a3eb748f40192db704a4019255004840284d00a116da02600a09400a3400693001a3c5388c2d814c00a512d713c00a4e0029345304c000a34b5453002944b504f00293800a4d1461300028d2d214c00a512d113c00a4e0029345104c000a34b3c53002944b384f00293800a4d140130c3917f0c45bc2915f0545300ad7c02b5bc0cd6802b5700ad5802b5300ad3c02b4b00ad1c02b4300a97c02a5e00a96efd25a00a95c02a5600a94ef625200a93c02a4e00a92ee824a00a91c02a4600a90ed92420028fc00a3e0028f40195fb5856c01957b4c54c0194fb4052c01947b3450c0193f0064f40293b0064dc0193500a4cc0192f0064b40292b00a4a401927006494029234f84840285f00216c0285700214c0284f00a1340084b00a11c0284500210c0083b00a0e80083900a0dc028360020cc0083100a09c0282600a0940181f00206c0181700204c00b48a8c17000858b2c15000850ae41329d044002d12b805ca70152b304c002122c904400210294044002d4002b6cb1cd82c606c0021a2a0064002182b704ca68112a904ca3c112b604ca64112a604ca3411000b449788e024034b10d2002b44b0c92001a44002522c2144ad417298054abc13000848b0411000840 15 32767 7 127 11 2047 22 4194303
def cc_3_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xa618328018008007e17e07c15545215204e24c14c04634604033e13e03c13c03a10f60e00c1063060060060041002000 0x24b002b5d00ad5402a5600a9570224ebb892b01246b8c90802a3ec008f40192dbfc4a4019255304840284d00a116fe02600a09400a340028d00092c00ad76fc35a00ad5802b5500a97802a5dbec93aec24abe891ade24200a8faf923d0064b6f81290064954612100a13402845bdc0980282500a91002b44bd0111b82346e0922f1148006511ba23cbbc4a00192400ad7000a340024b2f545ebcd14af235a00ad5802b4d00ad16f025ebb896aed256bb094802a4600a91402a3ebac8f40192dba84a4019255104840284d00a116e902600a096e2144b8495002a44b98112e203400ad42e1340 12 4095 5 31 11 2047 22 4194303
def cc_3_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd01760ae415c01b8017002e005b81b10d6202c405684864e7928ec09d8033106600bc217802b085404a801500270636306808099010002000008000 0x315044c780d31b340c500d318034c60d131b454c688e002a34c644e001934c5c0d31524ac5091800a3e0028f71f34fc74d2f1c347c58d0c02a4f00a92c02a4700a90c02a3f00a8ec02a3700a8cc0194f00652c0194700650c0193f0064ec019370064cc0192f0064ac0192700648c0084f00212c0084700210c00837c4c0d8008350020bc0082b00209c0082300207c0081b00205c00813d2917f4745bd1515f3f45300ad7c02b5b00ad5c02b5300ad3c02b4b00ad1c02b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068dc01a3300257c0095b00255c0095300253c0094d00252c0094a00251f391460025140093f0024ec009370024cc0092f0024ac0092700248c0085fcd41780085b00216800857cb4158008530021480084fc801380084dc481300083f00a0f80083b0020e80083700a0d8008330020c80082f0060b80082b0020a800827006098008230020880081f0020780081d0028d31035800ad5002a5cc3c96002a54bb0942f5248b9c90002a4cc3492002a44b8c90002a6cbb89a002a64c2c98000a34bd0522e614000a4f30934800ad12f3258b9494002a4cc2092002a44b789030714800651000848c181100295400ad7802b5d00ad56fc352bc8d2802b4600a95802a55bf08f400a3a0028d802a350028d00293953c4c40192d0064940284d00a1140283600a0d40282a0020a70402600208400a34 15 32767 7 127 11 2047 22 4194303
def cc_3_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0a28089062018801f0c7c01e43790175c5d017405c05682570d5c05508dde3700d423500d403500b872d04b012b04a0323148810088000 0xcbc1531503ccf417000a30cf8d6b3c356002d3800b4d00216b2e056cec1380084dce81332103e0020f71303c002d5002a340064d000c5e00317738359cdcd473434dcd8d2733345c88d0402a5d00a95402a4d00a92402a4500a9040195d0065540194d00652401945006504008590021440084d002124008450021040083d0020d424034002d732f04400a8d0019340020e315258cbc92000c5e0031773435dc94d6733355cc8d4731349cc0d0402a5d00a96402a5500a94402a4d00a9140195d006564019550065440194d0065140085d00216400855002144008490021040083d0020eb2e0360020d400b44c780d324454002d132923800a8d3281380064d317034002d2315044c600d000b50c90d03140347208e002a340d44e0019340900d000a4ccb117b2b45aca915b27452c98d7b2535ac8cd5b22352002d3800b4d00a93402a4900a91402a4100a8f402a3900a8d402a3100653401949006514019410064f4019390064d40193100212800849c8411800845c4c11000841c840d800835 14 16383 6 63 11 2047 22 4194303
def cc_3_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x870214284061008306081820208082020027f05fc07e05f417d01f407a0d46928a49c12508940230864a160c484120044110043c10e0400e 0xd7c4f1af09a00293400547800a531ab81e3560340030680064f000c260019246a0078d3c0d1bb1a7b7534b6e268edb8d0db6927b6c24b6d2494da091db212336124300147e0028f80051e80294f6c029600a51dae8a180293f6b827600a4ddad89980292f6b425600a49dac89180184f6b009600611daa82180183f6a80760060dda981980182f6a405600609da881180181f00503600605da7009cfc34f9e469735cd1e479a1802a4f91049600a91e3c121802a3f8c847600a8de2891980194f89429600651e1d0a180193f84c2760064de0989980192f00525600649df6891be904f001096f64129e6823b8b046001086de00fda681f31203d00505e0020ac0141380082300303e00206c00c0b800813001690d2c1519602631e04c692078cf8550004a43481446700d8cc41919582e32504c001090cd811000420000b50688680cf40d1a1a2833c14468c0d8ca8131a202e32904c650098c5c131a1ab2342348005688d0492000d22000948680288cdc1b19803232705c64409800212199022000840 14 16383 6 63 11 2047 23 8388607
def cc_3_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0570290b3c39c0ca113489804a0a20d1008804401d14e807402c395049844c02408e106823011800c0030c1800c00018000000 0x37e23800a8d37d1380064d36b034c78d2315248ddc91318230c5cd437425cc549637a244e2917b8945ae1915b83452e08d7b8135adfcd5b7c35200a93402a4900a91402a4100a8f402a3900a8d402a3100653401949006514019410064f4019390064d401931dec1780085ade41580085200a0b80082a00a098008220060780081a00605800812ddc913663540028e315230dd09700295cdcc5400185cdc814365354c548f000a34dc04a002924dbc0a001824c5091367354c5c93318344c5091b67245dac8fb6a23dd9c9231823cd9cd3b1534d00292400a41d988e765231c789331523cd8c4a002924d880a001824 13 8191 6 63 11 2047 22 4194303
def cc_3_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40de12e83683b405a02c83640a635206901480a20cd126813019804c0228e5af2c01408a0050020210008002470c18600282005 0x18440065500194400613000844006110019440061700184c00a4d16b3500065139a05ce641539804ce5c11393044e4c8c3953500065339404ce48110ab24000a910019440064939005ce3c1538e04ce3411000b4f002d3800b4df2493fcc24bda4927bd247f2c90fca241f248ffc723bf0c8e7bd237ee48cfad23100a53fac14b00a51fab14300a4fc0293dea84ec0293700a4d7a913300a4bfa412b00a49f9f12300613f9e04b00611f9d0430060fc0183de700ec018370060d79b0330060bf9602b00609f9102300607c0281b00605f8c013002d131e03400a9738825000657387150e0115000b44e148e002a34e104e001934c5c0d000b4800212374044c600d000b50e00d037705c0021637a044 13 8191 6 63 11 2047 22 4194303
def cc_3_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4727c8320c82c6b02c0b02c0a8a82a0262982609096e54514404d3340d0304c0198511405010404 0xefc9031545ced8d73c224000a573c0150006173be050ed4d23bc25ceec4a002924ee80a00182400a493b0024ec8063af014ec849001824ec0063af014ee093bb724ded88fbb523d00a4b7b412aecc4980292500a4900182dec40abae0260060940182400a51002a5400a9100294c0025100294400a9100295c00a53001834bd0d4002a44ea0573a7154e98533a5144e84513a1230e8cd4002a4ce88533a0144 10 1023 4 15 11 2047 22 4194303
def cc_3_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x971e34a8d02340871986660057c15e056065705542550154053093c44e04a262608845172850314003c50f003c00d080ca01080400004000 0xf85153e023800a8d3df1380064d3c4054dac0d000b4e002d3715249dac907b6239f108c40293d00a4d40183d0060d7dc34af6cd1b1524ac5091800a3e0028f7e834ff9cd2fe4347f78d0c02a4f00a92c02a4700a90c02a3f00a8ec02a3700a8cc0194f00652c0194700650c0193f0064ec019370064cc0192f0064ac0192700648c00847f74118008450020ffda03e0020f40082f0020ac0082700208c0081f00206c0081700204f74044f48d03d1340f40d0002a5cf5c9400195cf585437705cc5c13000b5c0020c3d2240f44503d045400a8d0019340020e000b5c00317800c5df60d7781359f54d57d4351f4cd27cf34100a97402a5900a95402a5100a93402a45006574019590065540195100653401945f381780085df381380084a0021240084800210800841de40f80083d00a0b80082a00a098008220060780081a00605800812da8d437a244da8d63c2354f14d2000a48f10903c834af08d1800a4a00291b1523eda88f6f4139e8c4c56b039e540c76b35cf10d33c6248f20d43c634ced4d031525800294002924006093c634ef14d0800a4e00290bc423eed48f40292d00a4940182d006097c1140efc103c1240 14 16383 6 63 11 2047 22 4194303
def cc_3_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x870218186021418501f877e01f807a11d847505d017305c817201c805d54d293304b852c083dd0e042c30a04241021c08002000020000000 0xff8d01fe1a04004587fe8a0006901fe9180029407f6260fe8131fc0ae3f7154001030fbc05000d1a00183c00505800207000c9200192400524800a491fa125002a4600547cfcc8c9f90a500194600327cfc44c800c9680292a00324c00649400c923f004a71e08cd400f9f781900082900304200206401408c1235a0056ac00ad3a089a141025a0034ac00693a07921001a3d0054740068d800d1a801a3481a2bd02c56a040ab40415280629d004529fc8a33f614200327c0064f400c9700292d0030b4e30159a702700184d0010720020c40041480082100303a0060680040c8008187ea02c006055f700a00081176c0a8f41150005aa002a34003268f101518f02631503c0018bc003175f61acbeb3517b069afa8d25ea9a2b7c3410054ba00a95401526802a4900548a00a90400cae80195500329a00652400ca28019410010b4002165e702b00085179c08c002115ee82237b03e00107aef0111db02a3dc04c62a078f8cd01f11a03e13400054b8f9894000cae3e51506280b8f6c0f1f19203e2140 14 16383 6 63 11 2047 23 8388607
def cc_3_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21d1027852c49604b025811858c046022049204219d10d065842c011148803c21e00e0448a24012009002880c20600204100002 0x7280a80021220f8223d1140726068006d420e1a03d61507240890684f00149a41912c0010310600500049241502484a8bd09114800d2f42025200349b05092800d23001a4500347d03c8ca0f0af41d15a8362ad05c54800ca700194d82c27c00a4e80149b3f613200325d0504b400c2d3910566a609c00613400c1680182500303a00206400c0a8008110034680064d1fa00a001a347fa2880064d1f980a002a34005248fc80500151a3fb144005248fc405000d2400294871c0a8002122070220008188180282ac0d2051ae4093500010b0e3c151c682240714c80c2880020620280a35003c001061008051ff1203fc140 13 8191 6 63 11 2047 23 8388607
def cc_3_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xee07607b01a8c9504906289140841c201e0ce827403905c80d056023001782bc05a12d0168094814d8a003081020800304006000 0x10885021f1a4c3d34100329b0f052800ca300194500327d0844c8004250008466ae07d0600ca24a2cc484510034bb10096800d2b001a5500349d08090800caf00195d88e29d0b052a210a341714288227c00a4e80149b40413200325d1004b400c2d39b0566aa09c00613400c0e80181a0010320020621f80b00181587602800204400ca24372580034890cc560b58224374508322490a40921a924002a44832290e601500042439a044864278f444b2191a043345086227800a4d1eb0964300140036b8002161cc82a39704485a0290540b00040e42914a00328c0064fa0a89942804a73208c0020f80041943945e8708a50d896800d2b001a4e00349a0069160a12143415e85e2b50b855a160a900194600328b0ac4f80149d0029368022640064ba0a09680185a72c0acd5013800c26c2a01600302b09c0521192841c154003288e54111e889242202484468108d141eb092421024 13 8191 6 63 11 2047 23 8388607
def cc_3_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81ec03487a40ce163131818c0c605e16f01702b803c81d82e036e0b701a84d402b014048083821810c005822c00a30500184003 0x1185141eb91a45f0347440a80021222e8223d224074206800ad422d1a03d72507400891608f22b8940019240010511580900051a4540348c68bd189148015af45e35200569b14cd28015a3002b458b84bd16c96a2c92b45525200549c00a9340151f45323d0052730444c400c96c5212900324afd84840142d39f0566b609c00a1340141e80283500505a0020a4014128008210032890dc96000d224331588322700071622682645045989e8a200697800d2e801a558804a50d892800d23001a3e82046400655800caac4e14e85e29513051a0e8a144b13e00527400a4da0589900192e88025a006169ce02b35804e00309a0060b400c1280181d00103200605400408c3e0148464a111855000ca243d0146ae0780020c2229203d114088a680007142231a8002a4c888480f58502218260009248780280061721e01600081c 13 8191 6 63 11 2047 23 8388607
def cc_3_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0740fa01cc1e6067323c11818424201f86fc07233709b80d816c03115688b40580ac01504a8054022203b61c00620108080001 0xa5723d09e00092c8c04811f0d263d9a0802a4d8f449400a91801522802a3e8be464002528004a335f13e8ac26521d16643228802b5d8fe6b400ad58015aa802b4e8bc68400a9780152ec8524e8d449520091a2a921002a3e8fe47a0064b63f09480192580824200a169d482b35d04e00509a00a0b4014150008290010511f409801412c7902400104200a9123a9ac002b448e24b0bd01123aa284582348ce069160922398a400194474c0a8002121d40223d223c8e02511c0d0238a283d723c8de25000649237012002b5c0010b0e9c151d282246b0248a82780024b233925002a4600547d1508ca330a53a714600127c0024ca3ba2f4764528e86b400ad58015a7002b4d00568b14cd0a3912f46d25a8d84ad1a894801523002a4500547d14c8f400c96c6912900324b0044840142d3a40566b809c00a136340130028258ca049184d422d12a002a44746088f488d23001a460340 13 8191 6 63 11 2047 23 8388607
def cc_3_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x82020027e09e457901e407901dc27509d407501d407309c426920e703804d433404d003208c8012804410d102c2090824008042000218002 0x24c8924930249302492500924f12649d14092e2492701024901249923093006125cd10014a2494230926061248d1000ca249b4547886a8f209300051e49a12892c2492540a2488124bc45d9748b534d15a6722acbe4547b06bd2f0d765d9a74ba34d91a4b32189463b124c6224100547b2d88ea5a91ccb423896046c00a8d40151a45523189e2b31205461c0a4c2414100327b2a84ea5489cca813893e26c0064d400c9a4171317d60baf78169dc82b3cf05575a0a8db8139c1826b7c03d7bc0740020e40041c4900367a806af280d000418802a448ea6b000ad123892c4582380058b122c1324722cc8d4510056bc00ad74015aac7f3528e869400ad180152b002a5591849d1b492a4512345b24200547d1fc8f40149cc1213100325b2244a400c92c0b1210050b4ea8159b002700284d00507a00a0d40141680082900504a0020863e0124613509084a800a9123d81235f03c001060f48902418a04833400058a1210d41eb92000194c9042812041300051a47a024 14 16383 6 63 11 2047 23 8388607
def cc_3_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9149008a38437c47c07c07826a76a06245e25a25244474404404024003e13073002842422021841611601601220e2007 0x99a69d330d3665927471249994485324906641204b723a96246d31853a198a4cc31429842833045025689d4a513698009d2fc135f081d49b0367a08a8002d525e82a3b605462a0780020c1e822a000b4476a0a8f200d25c9204b814096e8a800a8d25609c4a41347680a8f800e24d01a3e004a77608cdc00f9c281eca31249320492884924c0124b33409642812844924b8124b14548b04792ac4a2500923b3054005051258092579204ae1407640892b51525611c4ab234003268ec4151ef81c4950347be094ee8119b781f38403d9442492500925189249302494e6812985025089249202476008928c8c2510984a134475e0892951520c91e4a4128940248eb815000c14491024 12 4095 5 31 11 2047 23 8388607
def cc_3_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6053029813079414a0220c92048022090046c53601b00d806c02e21700a06482201100050c28010108004001820c00018000000 0x31726c9ae4c02309be2b93785426e82e4dc0500016a12fcd018a9a6b143450014920029066c91cccf2319e08bd2ed176789af3d835d9e269d3c0d26699a14ce34197c6813bc9780152e802a5c8da4b200a956771294ed2519d44a139c57800cae80195c85e2b2006556720a94e31519c02a136c17a6d02ecd805c7c8094ef4119b881f38603d7c6090f040d1f10243bf0349ac6b93549426a0a83e1048784069348d72689284d015099e0b92e4902570a049e0347a4699314502638a64c41409724752cc8da5789d4a61367c60752740d9e89a64c714098a4993109025c11d4b223695c27529c4d9f101d49c036 13 8191 6 63 11 2047 23 8388607
def cc_3_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x9306346726dc027001b826621980640990062097c33c8ce043314b85271c98125049011b246c01a0454514044c10c1c2c10a042410024000 0x1690002d28005a34fa24997a4820028e400518cf845e9788bb3ecd6a7c9accf13569786a33c4d19ea9a2802a4da0249200a91635120c772398c6462006536800a48019458582830e44e612898be805a7920ad3fc11a7f022cfd0446ec07ce280f66b1a23c60549a46a93e8151e822a4582380054690644e000c9a3c4054001070dac0d0004144f70240010313d4051b312a3c824c0014793ed17a7ca2ecf04559748a4f54d5a781aacf834e97469b23896643928802a3d9ec47200a8d62d918c501598922a20064f67a09c80193583a262fb0175f382d3c70567a60aaf0c151ba82738904d9e607ce040f5b481e0008397d406af9c0c8004188008300016b8f40d32761284e21500016b8f40d32759284e11509b20b8f5d172659184e915c9cc2a137c17275a2e4ec35c99468000a972740ae4e51509bc0b9325141e91a63d234c9d869d3acd266a9a14d1341990680f98129e002337303e71007b31c8c1eb22e4c62309d22b93a05426e82e4c5230988681385172711ae4c33409cc4b939494000cae4dc05c9848a0f44d31e89a64e234e9c2693350d0a681a0cc13407ca094ef8119b901f38703d 14 16383 6 63 11 2047 23 8388607
def cc_3_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3016406bc1d780ae035c02a42d401a80150029c0d2038048f811ec0bc827900f201e4039867202e401c0138007000e001c002d9502b204000800002 0x14788c2901a851f14ca3a28800a4d28d9a80019447320a94681328c822515044a2a46145cd428b0265140440018bc0031769b1af50a359a726a54e0d469b9a853634ea6a6934ccd0a991a0d3125e7984b5428965b492c3bd256a604a54bc9469692752b24aa5248d4949080051f000a3d00529a00a51401496d2112900524b47048400c2680184500305b4600a400c12d130210018b8002d300042400084067a489424d518a91831523c0014694344a00149250c02800304809093000528509248a206bd43cd6a871ab50b35200169c002d368512d50825600149c00293400526000a3e00147a00a4f68389c802935a0c2620060f68281c801835a08063a3d17f4422f68545bd028b59f915f3422b660453c8e8a590cd7f1b9af63435bc526b5894d5f051ab605353bcc6a4002d3c005a7000b4d0054bf77c96c0152bdd525300549e00a936ea125ae824900548e00a916e9921dc824100547e00a8f6e291ddb523900546e00a8d6da119da82310032bf68456c00cabd9715300329e006536cb0a595f14900328e006516ca8a1d8a14100327e0064f6c389dd7713900326e0064d6bb099d6a13100325e00a4ac00c93d57123aa00be00216ea102d53a057a240ac00214e88827d0304e64009b4440fe8181f37803d69a0780020ec0041c8008336720640020c40141780082b00504e00208c00c0f80081b00302e00204e5e9ae000b4c 15 32767 7 127 11 2047 23 8388607
def cc_3_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8b64d0b3197a23845986058060162509405012248111440f23c0c3300c0300751c0611801500400 0x16b8ed8111e822a002a34003268f10110005a43740446d60695051b192a34540464a7e8c14f91629ea2853c36c7026d0f54d929d9b00008586f20780020e00041836a3587846a80028d18a91e52c34aa5468cda88f5b591ad24139a4026346c0e68b81882435ca684b80028d001492001824692498c548f2971ae52c35062a4b0c551700052852a240a504b949c4a0014925260280030480060d2921a8002a4474e2a948c532910a251e144 10 1023 4 15 11 2047 23 8388607
def cc_3_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20d20ca4ca0ca0c24bc39d09c09449028e18e088370c6e16836616416405e35e05e05455024e14c14440fb0e0064003 0xb40abc4615744c1fd02655b15cab42a8002061f780a00192413c080d400f0015ae5693500034b95a094000d1a56715c2882b1590552b08a856014cabe291570512ac8a034e04c001031560052a922a000b540054680064d0005a231e04c62a078002d42a91a037705caac8d1555182a0a2e554458a808a8c89141ec1ae553358aa26a8df0d42a302a37b03ca6808952d150005a2024034a50088c540f0005a854b3406280b95248e00151a5481380032694b80d0121a83152580014600029318a92531424600147c0028f6a7a2f54e452a9a6bd530d6aa51ab54735200169c002d340151e802a3900546a00a8c400c9e80193900326a0064c6a302b000855a8a09c002136a201f00083da860780020e40041a80083200106200a970dd12800195c0502a0002d118b82636b044 12 4095 5 31 11 2047 23 8388607
def cc_3_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xde06e0748b983c61e303180fe47623b01c06d436a03405886c406202c15600ac126c100c6863011800c004082001000410182003 0x15f8d02bfa2800094cafa27800a4d21800a001b5c7320a9464110004a600081885a02961917ac2a2958325a0034ac00693800d26801a45b0448560057abe0ad57b156af42a400253800ca680094c00329400651800ca2800942af227c00a4e80149b55f13200325d5ac4b400c2d518056a0a09c00613400c0e80181a0010335e005800c0ac270140010235ac92000cae00194ca080995c455000ca2517044a2c0a80021220f8225150340036a15c4d028a02256f13c0052695b84b00040c4180140012495d517aba229001a4d00348b5cc57ab90ad570156ada2a400653800ca6d6c13e00527400a4daac89900192ead625a00616a8982b50404e00309a0060740040c8018150010220068d2af0a200193400546957451001492000b44acc8b159514000d20002940ac62b9588550004a209e0146a00780025300040c402014 13 8191 6 63 11 2047 23 8388607
def cc_3_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xf20f903a89d01e80710f78580fb43502a801343980cc025832818e1c70210b0803f19e04e0444b2008c106002430e1070008c001 0x5a2001c50005499674900140a035703cb346a0002d02218260bf0406ae0796815a2cfab0001a5cb244a1678570b18ac59c154b182a166c532bd0a4599144ada280d541300040c5980140034b858494000caa0019446a8099620050b092c001a54b0449000691000cae00194c00129000251000ca035304cb1e2a8006511ca822028124001288e4c0d000da858f3400502a0002512c689e00293404a2582fc052ca22f5934520034bd64894800d26d8924a00348c00691400d1f568232b222bd64056ac70ab58c15200329c006534004a500094600328a00251000ca158b13e00527400a4dab089900192e2c225a00613400c2280182d00304a0060740040c8018150010220024900042000083c0034b9624942b592000095c0032b0006550004a8001944a0a098002062c400a001944b084b0006912bf8ac51b044b088a15b84921481200092482a0496049200152256e148a340a8002121cd02257e13c 13 8191 6 63 11 2047 23 8388607
def cc_3_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xf037707b81d81e22ee0f587ac0d6047921890c0801bd0de80f01721b901c80d05660b300db06812e19508a024c1221023c100002 0x2d69245bf14800328948c150004243a8044b782516f0d02dea28000a4cb7625000649237012002b5c74e0a9488110005260008288d604971117ae1a295c135a0056ac00ad38015a6802b45b806856f897add12d5b9256b704a400293801526800a4c00549400a91801522800a4200547d6a88f400c96db712900324b57c4840142d521056a0e09c00a1340141680282a0010536d809801412c650240010436a8d200152e002a4ca0c0996bc95001522520044a3e0a80021222e82251e0340056a16bcd028e8225ad23cb58250006490004144560240014696cd17ad9229002b4d00568b6c497ad812d5ae256b564a400a93801526802a3eb5447a0064b6d4894801925ab224200a16a8e02b50604e00509a00a0b400414802825001042006512c212c001a44afe2b0002d101289c001c58adc270002d02268265a7568b4cac05a496000d2a583248003489694570b28ac5a4154b202a168c532be0a45a2144ae4280d60132cd0aa001944 13 8191 6 63 11 2047 23 8388607
def cc_3_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0730b903c80dc26d07681a83d01593e98d24a920460e283140880c306007000762bb00c465c12a10a2c4821440a0020c004000 0x5d8254005488002d10016281ba24000329976c501af81e5d83500016812041312e0a035f13cbbcad1775580015ae5d0350bb84b8bb0962ed12a5ca250bb24996e0922eb9225ab2406ba0980020a2eb012002b5c5d66a000a9500152235c04cb8c048bacd60015aa5c034800568800a97001526000a4800148800a901ad8265cd254005488e8c110dd11a000a4474206800ad42e69a01ba2500014886e08f2e58940019244b804974917ae8a29002b5eba06a400ad36e39a5002b4600568b73c97ae712d5cc256b944a400a93801526800a4a00148c00a91400522002a4200547cbac8f40149cd6913100325b7244a400c92d6112100509a00a1140141e80283500505a0020a4014128008210014680025000049e002b5cb8e6a16a8d000052e002a580054a80029400152250704c001051718090015225c23580056896f4962920225c2450b5a46919c0d00051a454034 13 8191 6 63 11 2047 23 8388607
def cc_3_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40e80b305845c205d12c0b600b0053169813c49e04f0250b28094045162811408a04502280fc63331804a864c2240910478400f 0x2d518a81e0008300016897b00d00151a5f7138be42697bc0e2f581a54904aa4e08d4340f99481edad23cbec2517c4490014145ea024bee4717d88d000c9a5ee038bd206952012a9302350c03e65007b5b88f2f90945f11240030517a0092f791c002a34bdc2700064d1b581a5ec24c0014797ac4a2f50925e9028bd004981116b0022b5ff35ebfc6bb7f4d3afe1a6af3249ba248200a8f6fd91d5fa239bf24717e08d80151a802a34b564625a8526c98a080193dbea2757d04e6f989c5f013600326a0064d2b6898d4705aa4a0ad42c13993826b7c03dbda0740020e40041c5e70367a806af280d000418802a44b846b000ad12de92c000b4437047000b162d691c000b409160997955a2f22b02f23580056a9704d20015a25e325c5dc4b1788952e71285e124cb74491780912d812036004c 13 8191 6 63 11 2047 23 8388607
def cc_3_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0540e905480a405202805400a004e0a7013809813e39f00f417a03c05e00ec13509808b825812a08b284842401008704188003 0x1878d72a582452a0347a08a933c1730b092614024c2c24984c0930a092613024c3669d868d36de924e10241c324758608dabf8a4e0e141c2e2758544da5f826bd0045a960758480db0822860e4506ee0b988d17b0422ee2135e7b06ba002d65ea9aae223520016a2002d43109a761f349c3a685870d07089a0002a5db744b200a9570792880195daf82b2006557068a8e0c05e9b40bb3601700042cbd5055c160a4002146a5025529046a1c07cca80f4005a200083062a0794340f28601e5fe46cc126b9820d330391c002a34c0c2700064d285826000838a70068002d11e401a3c103477e06980cd7301128601150784068002d2000424374044 13 8191 6 63 11 2047 23 8388607
def cc_3_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03c87e40f207807b834a59e1c91a10f0417c1bb0dd02dc36c0b505984cc06019764b0258028108304001820a08308180003 0x16b98f89431e8a83740440016998d517aff22ee4235ac826b38f0d5b201a8bd834dc7e694002d24005a463c3467aa68a002d0401526e3b24900548b6e09057a91cdd223100329b8e852400ca2d7a1412d82736504c6a682d52d0567b009b8e412800424800848c7008d3f81167e822000841a2007ccb00f71222a000b440480696b48e00151a56e1380032680020e1b581a623464c6c6b98d4d328782633e040a140780020c30f1a26204540016894b00d0005a86203406ee0b8dac0d31222a000b44a580693dc0927a80a509254a58498cbc1531582631503cc668bd8c914b189ab623355c6069d8bcd340151ee2e23900546b6c08c400c9ee2d13900326b5c84c6a602d52b056a1e09ccac1371601f38103d6d20780020e5f501ae2a032001062002d70005ac000a50a828d80031a2a0232000c60c508b189d142ff9b6623358c4c0d80021828701e33c0300016b9890d33101a0000b5cc40698002d73101a64d905c 13 8191 6 63 11 2047 23 8388607
def cc_3_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40731f68db40ce367032857c6be05f02f81646b20570ab81581a0350028013c19e04e0638e533280120880414b0808304006000 0x31022a65b2380054699584e000c9a000838c9a0689788e00151a0c01380032680020e01201a619454cb668800a8d32a89c650134c98068e140f62c01ae184540054886e08f32a09464f124c9604985d1532b1a2655238ca84680064d32501a38403d83206b858d130aa2a001a4404a4799404a327892649024c2868984cd130922a52c24cc9a4899304a32589264a028c920499151771922d61d456c4e8ab845152a09af65f35dcbc69d8c8d34005a5000b46cba68a002d132e1a15e4259bba4a370c926d9120802a3dcb44759648e72c11c65723600546a00a8d2e5118da6159b3e2a3614526ba0a080193dca62759484e72889c64e13600326a0064d2c6098d5505da9c0b54cc15a9e82ab8304d9f008ac880f6a701d000839c9006d4fc0d69b81a000831c408a8002d50005a0000a48c8c8d1915182a0a2e000c58a808a8003142ff1b06313540010b19101528801e6033449f40a8f41150005aa4bd054 13 8191 6 63 11 2047 23 8388607
def cc_3_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8aa239c39c09639609608c58c08448408407e37e07e07e07e07457406c46a166233a3203203202c32a1281261051002 0x2a0a3667d458cc88a14f0db0015366802600032d99fc5831303637103c0016b99e4943388a8000b5ccf04a19c0540dd22e67415ccde2a19e51733c1ae002a5cce62b99b85431f1a760234271007af5c0d41422e67415cce62a19c5173381ae66f25ccdc4a00065731e9a760134270e07af580d40062e000b506ee0699f517b31a2ee7c35ecf66bb8f0d3b001a167a25e0054ba00a9717712c802a55cee4a59d89473a92867215e0032ba006570b28ac801955cda2a59b0547358a866a05ecd20bae180f5ea81ae6735cccc4a1994540005a237003c6de07997d5b3322b264046cc388c998cd73041a6000b480016898d4d033111c002a34cc22700064d29903236e04c0010714e00d2a922a000b54 12 4095 5 31 11 2047 23 8388607
def cc_3_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xa30fa202a181a1019c0a9b819b809b018aa18a808a017c1c6a2455a92fcc2c862b822b802b802b802b012a021e181d811a07138d138013801380032101830003 0xc5e0018bba74d67501a8802a4d00548a00653400ca2e9f05e0010bba5c1380042154603600106af740d18a822349034628068002d134e9ad69c35600169c002d3590823000845626089a6c0d80041ab3a0340018a8002d700062f000c5dd326bba60d56a09a6e5e349d1a68b970d040152e802a5500549a00a92401522802a410032ba00655400ca680194900328a0065040042d000859d2e0ac0021440042680084a0010920021234b8230008450010820020f40041a800c500018bc0031773d9aee5e359a806ab970d474a9a6e943450054ba00a9640152a802a5100549a00a91400cae8019590032aa00654400ca68019450010ba0021640042a8008510010920021040041e800835a828bd98d16aa022b686452bfe6bd820d6b189ab63535200169c002d3401526802a4900548a00a9040151e802a3900546a00a8c400ca680194900328a00650400c9e80193900326a0064c40042d54605664209c0021359081f00083d6260780020e4004190008317b069f2ecd2dea9a3cf834300549e00a92c01523802a4300547e00a8ec0151b802a3300329e00652c00ca380194300327e0064ec00c9b80193300325e0064ac00c9380192300109e00212c004250008477ba08c00210c0041fb1303e00107a0020bc0041580082700104600207c0040d800817001027aa517f5422dea6457d428a600ad7c015ad802b570056a600ad3c015a5802b4700568600697c00d2d801a570034a600693c00d25801a470034860068fc00d1d801a3700346600257c004ad80095a0012afa78558004a980094fd3429c002534004a38009450012860025080049f80093b00126e0024cc0049780092b00124e00248c0042fe9605e0010b60021680042be930560010a600214800423e9204600108ba441100041f80283e0010760020e80041b8028360010660020c80041780182e0010560020a8004138018260010460020880040f80081e00103ba1d1a32fa30540454aa26a9910151bb01e000b5caa4698002d30005a4374034d0c8bd97d177199ad621356d1c68da34d1401526e8c24900548abb0906e211cdb323100329ba2c52400ca2963141b0c2735d44c6a782d536056d1408da24115c501ebd8035cce6a9881150005a21b82380054680944e000c9a024034d0ead99f559320a3661f464d0c6b98d4d30005a4000b44c106814d4191ba82650a03c00106190917b2322ee28455c088a5500d5b3e9aae5c34ec0869a002d28005a3684345001689978d0af292cdde25100547ba0c8e40151adce231b4e2b368054400c9ee8213900326b6404c6ab02ed3e05571209b2ec1159281e800839aa806a0020c73ca2c6664506e60799c516332a2837203c 16 65535 7 127 11 2047 23 8388607
def cc_3_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xba12e80b612d80b506d40b502d40b20e3e38e063418c05c1c6f05bc06c0dac14e749e7260474919106010e283410c042c10a040490004000 0x3608a66c0144001031afc05000d1c0029386a0089af40d1a781a6b915cd702a9adc053651ad002b56d9269400ad1b6412d001a56d8e49400691800d1e802a3a00346c0068d400d1a6c615ed8a2b5b0855b5f0a96bc14ed76295ae851b5b0a100193e00327a0064b801496b4e04600308a0020e4004188008290010420060740040c8018150010220031518d9a03770340018bc0031775a1aeeb335571469ac74d27591a2b163410054ba00a95401526802a4900548a00a90400cae80195500329a00652400ca28019410010b40021675682b000851d5a08c002115bd81b0008356e80680031418d9a037a0340016b80031780062eeb035d63a6b2e18d558b1a8eaf34dd5c68a00a9740152c802a550054a200a9340152280195d0032b200655400ca880194d00328bab41780042eead04e00109200210800420b7903600106af740d3ab1a7f4d34be8e68fc6cd0c01527f1524b00548fc3c90c0151ff0323b00546fbcc8cc00ca7eed14b00328fb9c50c00c9fedb13b00326fb2c4cc00c9780292b00324fad448f5882780084bd5808e00210dbc01bb4d036d2206a00a0bc0041580282700104600607c0040d801817001026dd00d0004ac6aa154d320d9a54192a082e000858cf60a8002142ff82269d14c00128182015304822377034d4a8a1a9c5b0004b068d06c0010d15001900043069805cd280a98c4113120225ad044adc088dac11352ab26a4348005689a8c92000d22000948d442898d41531b022024034 14 16383 6 63 11 2047 23 8388607
def cc_3_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa1aa0aa06fe6e06836806806616416026006005845805425025004841b71621220e20a2062060060041002000000000 0xdae6e645edc88a5b8c96800d2b001a4e00349a00691767921001a3ed8e465b8457b6f8ad6de156dba2a400651800ca2edc13e00527400a4db5d89900192ed9e25ad4811800c2280182d00304a0060740040c801815001023b5455000ca215d044dae0285640d000da86d5340da627800a4d18c8966d2014001249b340536681600081cd9a2740064d80041d000836db48bdb6514800d26ecf24a00348c0069176c0af6d615ada82adb4454800ca700194dda027c00a4e80149b6b613200325db3c4b5a8823001845d9c02c0060576600a001a340032680068d000c9a002a3400524800a8d001492001a480052902ac0d3621ae6c3350 12 4095 5 31 11 2047 23 8388607
def cc_3_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21d01cc2cc0cc0c44c02c00bc2bc0b448778608607e47e07e047c4604224014003e11361011000c20a10a0043040002 0x37f8122e20340056a1bf4d018d11e6fb128003249be80900051a6f5024dea2780024b37a91d002a360012740024db8122f70145200569bbe0d28015a3002b45e004bdbf896b7e12b6f925200549c00a9340151f6f823d00325bbdc4a400c92eb61216b208c00a1177b013002825de8049bc88e00151a319138de206800697800d2e801a55dd04a5b8c92800d23001a3ed9046400655800caaef014edbe295bbc51b6b0a16ee13e00527400a4db6289900192edd025ad6011800c2280182d00304a0060740040c801815001022d5c1137601a3560340012480069777412d001a560034aa00657800caeeeb14edba295ba851b688a16e913e00527400a4db5f09900192edd025ad5411800c2280181d00103200605400408801944003489b941118c8926e2248005488c645237009e002934 12 4095 5 31 11 2047 23 8388607
def cc_3_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x9402500873596265019406111840610115c45010c242050414100ad62a04a8028089c127009032400882210484021000de03000030000000 0xe4069ada8d2b8f9a371e345e3a688da88f40051d000a366d646bc344e573098ee50392ba063cfd1779f22d745456e868abd011518f9af73f35d63a69dcf8d3786124f0124100547bcf08eb9d91cf3a238e7046c00a8d40151a6f9231dc8293b6450400c9ef3413ae66273cc84e39689b001935003269b444c5b082337c045e4606dc840d78e01a31a238e342700064d38c81a002b5e0056ba00ad57889a970b34a00568c00a9580152af1824ee0e495c5c91b7f121002a3ee2247a00a4e76509880192de2c25200649762890b6004600508a00a0f40141a80282d00105200a09400410b5f044e28068d780d00051a002b5de226b400ad58015aa802a5e0054bbc4c93b82925712246df248400a8fb8891e80192de202520064975f090b5d04600508a00a0b40041480282500104200a910015a270d044634468c68923850a4001944e10250006490015ae70e45ee188a5c2cd68015ab002b4e00569a00ad177c1a170925ee0e4b5c1895b82929002a4600548a00a8fb7c11e802939d922620064b782094801925d76242d681180142280283d00506a00a0b400414802825001043bf4950015222e6044 14 16383 6 63 11 2047 23 8388607
def cc_3_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xccf21b56d0aca92916318c230795e0709a2681a064545411003c4f0384e0344d0304481001300400 0x18da2a000b446d4069cac0d39ea2a002a34e6c271cc04d39501a3630366fc06bcbc49394812739454634479cd44a397092728024e4e069cdd1539b11c735234003269c980d1b101b37d035e5e249c94093979a2731454632479cc04a397092724024e56251ca449393814725024e56689ca4d13939a2725344e588a9c80971b5126000a3ce54251ca049393014724024e448a8002d11b5822318344 10 1023 4 15 11 2047 23 8388607
def cc_3_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xd407a8034c0e803c418db5db4036805138a00538127004e00960d280a50046086058b8117002a085400a80081a10001c0838006020c0018000c48003 0x75c454000b44317034318034000c5075c34037a03475f46c31d46838646475e46068936c32536854036432236075d35c75b35437904454603485645f85145e85045b84a45a84945784345684045382845282535f81d35e81a35b81335a8103577f83567f13537d9352000b4f000b4e000b4d002a5f7d325b002a577ce253002a4f002a4d7cd24b7c2249002a47002a457c12437b5241002a3f002a3d7b323b7a7239002a37002a357a52332d923100195f79f15b00195779a15300194f00194d79914b78e14900194700194578d14378114100193f00193d77f13b77313900193700193577113315013100192f00292b00192776512376005f00085b75a05700085300084b69a04a00084951104750304637804534d04400084300084151103750303669203500282f00082b00282700082300181f00081b00181700081331645e73f45d75535a75435974c35673f35174c34631c345002a4d758249002a4570524170e23970223100194d7571490019456dd1416e61396da1316b405d6af05538a04d0008496b004500084136d03638203574634474435474f03431534474b254000a3c000b4474f34d74b345000a3a000a3675545e75445d74a45573e45231c35674a35531634e73e34d002a3d753239002a356fe23100193d7521390019356d613136c04638104536904475103675003574e034000b5c31b34c000b5c31b34c36704474b03474a45e31d45d74c35e31f35d74c34e74a349745342743341740340002a5d707259002a5574925100195d6df1590019557481516b205d0008593860550008516b304d6ae04536803637f03536403474635c71f03474435c71e03474234e74134d73d23a73923673713a73113672c03672203571d03431b454000b54720034 15 32767 7 127 11 2047 24 16777215
def cc_3_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0e40b183842c205e0ef016c3b40d906c80da3661ad19584a424e127013809c04e023110067c13a10f386843401808b04016000 0x651000d226e504406a248002490a900a77a2480054880d4520004a677813c005268006d70004a677e45eefa8a5df096800d2b001a4e00349a006917bd921001a3eede465de457bbb8ad776156eea2a400253800ca680094c00329400651800ca2800942ee827c00a4e80149b76713200325c54c4b400c2680184500305a00609400c0e80081900302a002044a909c00084400107054c92000d2200195c003298d44153b900a001a3400326800a8d001492000b44d7a069dac573b50aa000944d6e0280068e00149c350044001298002d01a781a770348005689dbc92000d22001a34edc2b9db4563b60aa769150ed0299d9c523b30a214014069c0a8002d118f01a000c54636680e29173b222c76345462c8a1d88db3b09b254135c64a6b19a4d51911a837b044 13 8191 6 63 11 2047 23 8388607
def cc_3_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xee17703b03d02d64e713303902c60e303007800bc15d06e817408ac3a2dd00dc36e03509a02c826402d15680b015800c8050400a 0xb44dd8068d5c110005a0356034f3c2b9e40563ce8aa785150f38299dd4523cd8a21551406aa0a9e0c94000caa001944a0a0a800651000d2251b044650249e5492001522328148f2627800a4d000dae79845ef2e8a5e5896800d2b001a4d00348be5057bc90ad791156f202a400651800ca2f8f13e00527400a4dbb689900192ef0625b41411800c2280181d00103200605400408f83258ef649000691000cae00194c00129000251000ca0504054001031dc8053c40aa001944a2e0880025136b80a5150340036a1e20d00004a278613c005268ca04b36900a000924f188bde2d14800d26f8024a00348c006917c50af78915af0e2ade1454800ca700194d00129400251800ca2800944003285e104f80149d002936ed22640064bbc1896d0404600308a00607400c0d000819f0402c0060576600a000811001249b3405000d2e78025000349854c900004ae0019580032a800254000ca2352054 13 8191 6 63 11 2047 23 8388607
def cc_3_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x85020c282060028001ec57a05e807a016a0580938a4d052c24a0520248011434501083410500140007631a0c506110c44011003830d0400d 0xa44dfe0494780d0015a87bc340001488ca48f3dd094001924df40480028d3e022f7bf45200569bed0d28015a3002b45f7c4bdef496bdd92b7b925200549c00a93400525000a4600548a00291001521002a3ef7047a0064b7db894801925ed22434181180142280282d0050540020a7db013002825de80480020840051a6f50240056b9ed0d40015a62dd3400014b800a9600152a000a50005488d6815001522002b44e1a0887208d00051a2db024390491eb852000ca2000a4cf58250006490015ae000a4cf648bdec514bd81ad002b5600569c00ad34015a2faf342f5a4bdeac96bd512b7a925200149c00a93400526002a4a00548c00a91400521002a3e5ba47a00a4e7b809880192df50252006497b389080284d00508a00a0f40141a80282d00105200a09400410adb2380012880024e16e9a4002b440054b800a931ac82a7a6024001688ca04e37881a7a22380054680d44e0005a07962580034a9df092000d227a415cf242b1e8c553c48a87a114ceee291e80510ad0a0358054 14 16383 6 63 11 2047 23 8388607
def cc_3_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60f60f60f60ea6adfa63a60a60a039e184d8028007e17a26896045e15a25815805235204e24c14c04c01d806b060003 0x1f7c9300051e7de128fba249f700a3ed8127f045afdc8acc98d7bf69aeb3634efd869bf2c927df920802a3dfd6475fa88e7f491c7e823600546a00a8d16f118f97149f162820064f7f289d7e4139fc6271f804d800c9a8019342aa262c58135be022fda036a7e06b4dc0d0005a2329238e320687208e3eb09c001934001681f28d60015aa7b0348005689f60973e312c7d7254f7a4a1f54933d59247d42445c6480d80150005a27140346be088002d01af01a7d225cf884b1f44953dc9287d024cf52491f3c9116f12035d054f706a000a9500152250705400548800ad1292022329234652491f2452000ca27c712800324800ad73e622f7cb452f946b400ad58015a6802b45f904bdf1896be292b7c425200548c00a9140151f7b823d00325bf0c4a400c92f6d121a0e08c00a1140141680082900504a002087dc1ac7af34800568800a97001526000a4800148800a9028302a000828f4c049ef095001522520044 12 4095 5 31 11 2047 23 8388607
def cc_3_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805c02c0934b9a04d01642b005412905402a004a19b28c846402e11604a044042000e0850828014006103001020800400008000 0x8001287ff1247fe0287fd02480834e80734d80623a80523680413a80213631b03d80103a7fc03672203571d03480f45e32545d80d35e33435d000b5933335580e352000b51000b5080d34e80c34980a3428093417fb340002a5d7ab259002a557fa25100195d7771590019557f915166905d00085954005500085176104d75b04531c03d69c03a50803637f0353640347f735c7f30343630443620447f3354000a44000a387ed46c7f646476435c32534c7f5238002a347f41380019343610547f2034000b4452c0347ef35c52a034000b54000b447df034002a347e71387e21347de03431a03d37e0351c823c7e61287e11247dd0247e72387e62340019347dc03431903d37d03503523c7e21287e11247db024 13 8191 6 63 11 2047 24 16777215
def cc_3_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc04d86603282863c205f86f037803c01d049554221f08a164431e10d0850628010107043801c00c084081820c00210004000000 0x32245e7ed45d82435a82335982035682235133434d82134a000b49000b48820346333345000b41002a4d81f249002a457a92417cc2397c023100194d81e14900194577514179813978c13176205d75d05554104d00084968904500084131f03d3820357f7354000a44000a3881c46c80f46475e35c32234c36c05450a04481b03480b344324454000b4436a03475c454000b4436a034315344000a3c81945e81845232335680f35533234e81734d002a3d816239002a352e323100193d81513900193515a13131d04d69d04a50a046381045369044814036554035000b5c31b34c50904474b03431b34071e03432c46c000c6832a464000c6081245881145032636c80f3587f6350368044508034000b5c75c34c367044324340314034000b5c32434c000b5c32434c50904480b35c71f0347f30348000348031247ff0247fe0348031247fd024318034 13 8191 6 63 11 2047 24 16777215
def cc_3_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03e80310d880c015a1ad01680b40541aa01482a40510658d2038e0c606283101860bc1c8d64011a183281020800208100002000 0x32445483d238002a3483813800193400083882e03480645483d344002a3483713883213482d03450d0365ad035805454002a4432923c83612883112482c02480445483834483723883623400193482b03450c03656e035803344802454001a4432823c83212883112482a024801454000b443170343183448003447ff3447fe3447fd3447fc45436a24c82e24482d12882c12482b02882a02482645d81845a80a4568114557fb45432c35e83f35d31d34e81834d000b4a000b4683e345000b443163427b12492e5241002a3d83c23a83b23983a238839236002a35002a347b923177d14915c14100193d83513a83413983313883013600193500193478513150b04663504531603d82f03a00083982903672103571c03400083174f034324454000b5472003482746882646032c45c000c5832a454000c5081c3687ed36032335436d0447ef344000b54000b5c 13 8191 6 63 11 2047 24 16777215
def cc_3_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x808180808080808080807d07672c3bd7398438823801380038002c18268b26802680268025822580169e148414011381138013801380099409010881010f0002 0x85d34085d45485c238002a3485b13800193400083885a03486034f85f34b85e347859343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084d00084b00084700084500084300083f00083d00083b00083700083500083300082f00082b00082700082300081f00081b00081700081389e45f89c45b89a457893453002b5f002b5b002b57002b53002b4f002b4b002b47002b43001a5f001a5b001a57001a53001a4f001a4b001a47001a43001a3f001a3b001a37001a3300095f00095d00095b00095a00095789015600095500094f00094d00094b00094700094500094300093f00093b00093700093300092f00092b00092700092300085f88e05e00085d00084f88904e00084d88304c00084b00084a00084787d04600084587804400084300084200083f00283e00083d87103c00083b00083a00083700283600083586803400083300083200082f00182e00082d86102c00082b00082a00082700182600082585802400082300082200081f00081e00081d83f46032a454346354510044000b5c34434c33d03432745e83f45d81935a80d356855346854345002a4d853249002a457c42417b22392e723100194d85214900194579014177e13915e13138a04d0008496b00450008415100365ff03584856482346c80c46432735c32234c000b48000b4432534050f05400083881b03462b04431e03482445e82745d8124557f045232a35684835531634e7f034d000b4a000b4684f345000b4431d342002a3d84e239002a357bd23100193d84d13900193578913150f04660804531d03d84c03a00083984b03675003574e03400083132c46c84845834b36c50e044000b5c000b5c84845e32b45d84735e84635d82034e7ee342002a5d7c6259002a5584525100195d7921590019558441516b205d00085938605500085150e03663103550d04450c04483f56c82246c80946432b35c32534c000b48000b44322340842238002a3484113800193450b0540008387f2034344454000b54 16 65535 7 127 11 2047 24 16777215
def cc_3_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xe7030e4c303081c20300294b2500940250094025008e1992a640190063058c063018c0630170730b0c003000c003000c002a1802a0000000 0x54145e65e45a33345668645288235e87a35a62235687f352000b4e000b4d002a4d002a49002a45002a41002a3d002a39002a35002a3100194d00194900194500194100193d00193900193500193100085a87e05600084d00084900084500084100083d00083900083500083187c044000b4e000b4d87b34f87a34b62234765d343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084a00084787904600084300083f00083d00083b00083700083500083300082f00082b00082700082300081f00081b0008170008131b8238002a3487413800193400083887303487734f87634b875347872343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083d00083b00083700083500083300082f00082b00082700082300081f00081b00081700081386d34086d45486c238002a3486b13800193400083886a03487034f86f34b86e347869343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084d00084b00084700084500084300083f00083d00083b00083700083500083300082f00082b00082700082300081f00081b000817000813864238002a3402513800193400083886303486734f86634b865347862343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083d00083b00083700083500083300082f00082b00082700082300081f00081b000817000813 14 16383 6 63 11 2047 24 16777215
def cc_3_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xc233041ba1ee41b122b83ae02a06a8028869c1a2d18b022c07b41e81606980060018005a18e223800e003800e00331426a060c1800600006 0x95889f15454105c00085832605400085088d04c88204487703c87003486702c860024000b4484f05c87a05489d04487603c86f03486602c85f024000b5089945089b06c88804c62204487503c86e03486502c85e02462004486d03485d02488c04c8810441b803c89803486402c85c02488b04c88004487403c86b03402502c89602488504c64d04487302c86a02486301c85a014899564897348002b44895248001a4400094889414488a05c87f05432204c00084868604400084087203c86903486202c859024000c5e000c5d89205e00085d89105c88f04e00084d00083d00083a87e03600083587903400082d00082500081d000815000b5c000c5e000c5d54134d33634968d345322341002a5d002a55002a4d002a49002a45002a4100195d00195500194d00194900194500194100085a00085988f05600085188f04600084500083d000835000b4488c238002a3488b13800193488503488d45e84f45a88845688a45232635e65e35a333356322352000b4e000b4d002a4d002a49002a45002a41002a3d002a39002a35002a3100194d00194900194500194100193d00193900193500193100084d00084900084500084100083d000839000835000831887238002a3488613800193488503482134f84f34b888347884343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083d00083b00083700083500083300082f00082b00082700082300081f00081b000817000813000b4800084887c044881238002a3488013800193400083864d034 14 16383 6 63 11 2047 24 16777215
def cc_3_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0056002c005604ac0150129c0d301a3074602801c98d8f091612280c5008903081610042008008fe05fc03f807b08ee119c830866100a8340a90002 0x281248b5014001b50002a5c8bc2500281500009548ba13c0029340bf014516034515034000c508b73405140348b51500bf0500008348c046c8bf460001a6c8be2608bd16c15a1688bb1648b91608b815c8b61545130440008188b4014000b54001a348a8154001934000a54002a348a71540029243900340ab0348af35c8ae350001a5000295038f0340009548ac14c8ab1440a501438e034000c508a82408a714038d034002a440019440019240a5050002b6c8b2360002b54001a6c8b1260001a54001a348b016c14c1688ad1648aa1608a915c8a615438c0440008188a5014000d6c000c5c0008580008506ad03c3ce034000c5e000c5d000b5e000b5d000b5c000b4e000b4d53623d8a223500294d00294500184d001845000c5f000c5e000c5d91235f90f35d90d35b81335990a3576683559053539013518ff34f8fb34b8f73478f3343002a5f002a5d8f225b2fd259002a57002a558f12538ed251002a4f002a4d8ea24b002a47002a458e9243002a3f8e123b002a378d323300195f00195d8d215b1741590019570019558d11538cd15100194f00194d8ca14b0019470019458c914300193f8c113b0019378b313300192f00292b0019278a41238a305f8a105e88e05d8a304f8a104e00084b00084900084389004200084175a03f6ac03d00083b69e03a53a0375120363cd03538b03400083300282f00082b00282700082300181f00081b00181700081353404c87c034 15 32767 7 127 11 2047 24 16777215
def cc_3_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xe417203901b84dc06a13483a01ca1e50310754d9e3481e4011c18e026852829013451610a8250128012088823c21a10328180003 0x1ba2348d5024002b501ba25000195c8dc150000a548da12800192425c02451f03451e034000c508d734051d0348d525025c1500009348e046c8df460002b6c8de3608dd26c2e32688db2648d92608d825c8d625451c0440008288d4024001a6c17626000196400195439e0448cb014176268001a64001a5400196c00195c00095439d044028140001a5d8cc25a001a56001a55001a4e8be242001a3e8b123200195e00195d00095a0009560019550009540019528d014e8c414a8cf1468b91428ce13e00293a0029368aa13200192e17612d00184d00184500182d00182500181d000819001815000811000924000850001a6c8cc26000096c00196800196400096000195439c0440008188cb014001a5400196c00195c39b04400194451b044001b5c399034000954002a4451a034000c505190348c846c8c7460001a548c616c1651688c51648c41608c315c8c21545180448b7154001944517044 13 8191 6 63 11 2047 24 16777215
def cc_3_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc0fc0bd05c49e00ee0b683909c21e006f8354a9e3481e4011c18e026852829013451610a8250128012088823c21a10328180003 0x603344000b4452c034000a50000a348fe46c8fd460000b6c325368540364000b6052b0440008388fc034000b5c80b35c52a034000c5832556c000d68540564000d608fa35c8f93508f806c000860529034000b480008405280345270345260348184686004648f636c8f5238002a348f4138001934525044000838539034002b6c300360002a64002a543ac0448eb024300368002b64002b54002a6c002a5c000a543ab0441ba240002b5d8ec35a002b56002b55002b4e8de342002a5e002a5d000a5a000a56002a55000a54002a528f024e8e424a8ef2468d9242002a3e30023d0029398b213100192d8ee1290019258aa12100284d00284500283d00283500282d000829002825000821000a34000950002b6c8ec360000a6c002a68002a64000a60002a543aa0440008288eb024002b54002a6c002a5c3a9044002a44524044002b5c3a7034000a54001944523034000c505220348e846c8e7460002b548e626c2ee2688e52648e42608e325c8e22545210448d7254002a44520044 13 8191 6 63 11 2047 24 16777215
def cc_3_72 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a8279a2798079807980770577007700770074065f2a3652330633003300261a2581228621031f831a8a1a801a01198117841486148014801401049f03030006 0xb5091a05c33445e66345a54045665c45263f35e91f35a91e356915352000b4e000b4d002a4d002a49002a45002a41002a3d002a39002a35002a3100194d00194900194500194100193d00193900193500193100084d00084900084500084100083d000839000835000831002a5c91c25000195c91b15091a05c918238002a3491713800193400083891603463f34f68434b919347915343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083d00083b00083700083500083300082f00082b00082700082300081f00081b00081700081393545f93345b93145792b453002b5f002b5b002b57002b53002b4f002b4b002b47002b43001a5f001a5b001a57001a53001a4f001a4b001a47001a43001a3f001a3b001a37001a3300095f92815e00095d00095700095500095300095200094f00094d00094b00094a0009475421460009453d914400094300093f00093b00093700093300092f00092b00092700092300085792705600085500084f92404e00084d92004c00084b00084a00084791d04600084591404400084300084200083f00283e00083b00083a00083700283600083300083200082f00182e00082b00082a00082700182600082300082200081f00081e00081d33246c90e36867c36453604c00084053103465c45e000c5a000c563344528fe35a8fa35667c346540345002a4d911249002a458e42418e82398e023100194d9101490019458c41418c81398c013154104d00084968904500084175f03d53c03590934490e46c81746054036475b3543cc0448fc03467835c9083503c003467035c9073503be03432556c53e46c67c35c906350002a6c90c26000196c90b1608f806c3bd0343c10343bf03490935c9082509071503c203481746890646467b36c53004400083853903436a24c8fd45a8f945633435e000b5a000b5665c35232534e81734d8e72498df241002a3d904239002a358d92318c71498bf14100193d9031390019358b913175e04d6a004a52f04653b04532203d6a003a00083990203653f035537034000831000b4452e04402403490046c81936863c36453604c00084052d034 16 65535 7 127 11 2047 24 16777215
def cc_3_73 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b018b008a028981898089018802818d5a4f57065602518951014c0a4b024983480347814584400b400040003a8b2c1d2b022b001728170017001602002c0000 0xc54001a4800294800095c0ab03493a35c939350002b64940358002b54001a6493f258001a54001a3493e16c93d16493c15c93b158938154146150000c5f000c5e000c5d98e35f98d35b98c35798935398734f68834d98534b98034997f34797a3459733437d9341002a5f002a5d97225b002a57002a55971253002a4f002a4d97024b96b249002a47002a459692432f6241002a3f96023b002a3795a23300195f00195d95915b00195700195595815300194f00194d95714b95214900194700194595014316d14100193f94713b00193794113300192f00292b00192793712300085b92805a0008598a30578a10560008530008518a30478a104692704576003f6b103d00083b5500373e903500083300282f00082b00282700082300181f00081b00181700081354f15c00095054d1448f605492304c63f044000b4492204c54c15400094893414492605c91f05432504c00084866304400084091a03493045093216c00096054a14432306c00086854006400086092504c91e04492d14432405c54914483d04c91804454814483804c91704431804c92d454000b4482e04c91604493056492f348002b4492e248001a4454715400094892c14483e05c915054900044000c5e000c5d54f34d92a34588f05600085592904600084589104400083d000835000c5e000c5d67b35d325359540355332351002a5d002a59002a55002a51002a4d002a4500195d00195900195500195100194d00194588f05e00085d88f04e00084900084200084100083d00083a5460360008353dd034000b4492203492345e92645a92545683e45233435e32535a32335665c352000b4e000b4d002a4d002a49002a45002a41002a3d002a39002a35002a3100194d00194900194500194100193d00193900193500193100084d00084a00084954404600084554304400084100083d00083a00083900083854403600083500083131504492203492334f92134b80e34783e343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083d00083b00083a00083754303600083500083300082f00082b00082700082300081f00081b000817000813 16 65535 7 127 11 2047 24 16777215
def cc_3_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ee03683b01c846012b154069e0ce067013805b0ab0928c90144122011007c33e01c0cd8240b1e08e047003411808420104002 0x7bc340000a5c002b505b345c7bf45095f26c95e26495d25c95c25895b2542de250001a5c173250001964001954001a64956258001a5400196c00195c000958000954001950000818951014001a6c001a5c16f25000096c001964001954000924035138001a5e001a5d001a5595625294f24a001a46001a3e93f23200095e00195d00095c00195a00195600195500095295514e94914a95414694314295313e00293a00293693b13200192e16f12d00184d00184500182d00182500181d000819001815000811001954000848001a6416f258001a5400196c00195c951014035124000c54002a4494c248002a4403514800095c94a13c002934001b5c58645c797450001a6494f258001a5494e16c94d16494b15c949158948154163150000c5478834000095c001b5057545c78b45094616c94516494415c943158942154155150001a34001934002a34002924 13 8191 6 63 11 2047 24 16777215
def cc_3_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa0fb0bd81ec0c6c6303085840c206102f07549a22472a08d0017e0bf01f807a13811618a824c226013008064001a18c04096001 0xb5c61e35c97503465e45d000c59333455000c5168e35e54135d97e34e97d342002a5d962259002a5597c25100195d94915900195597b15166905d00085954005500085192a04a8a204676303d55103597935c9750347df348975344000a487ec45897845476236c54135c977238002a34976138001934974034002b5c2fc350002a64002a54002b6496f358002b54002a6c002a5c000a58000a54002a5000082896a024002b6c002b5c2f9350000a6c002a64002a54000a341c8238002b5e002b5d002b5596f35296834a002b46000a5e002a5d000a5c002a5a002a56002a55000a5296e24e96224a96d24695c242002a3e2f923d00293994013100192d96c12900192593b12100284d00284500283d00283500282d000829002825000821002a54000948002b642f9358002b54002a6c002a5c96a0241c8234000c540019441c8248965148001944000a5c963128001924002b5c5c445c7cb450002b64968358002b5496726c96626496425c9622589612542ec250000c54 13 8191 6 63 11 2047 24 16777215
def cc_3_76 : Nat → List (Nat × Nat) := unpackCursorV4 0x830183008104741a7008698d680366836601660066006385638063014b3021541d081b831a031a001a00140c1381108610010e830e010d020d000d0002160004 0xab03499f34e99e34299d03d3ef0359ca45e9c84529c715e9c615d9c515c9c215a9be1569bd1559b91549b31529b214e9b014d9af13e9ad13d9ac12e9aa12d76904d55904514001d9a701a0008190008189a10169a001599c014000811001b44001a4c002a3c00194c00293c00092c00182813f024001b44000a48001a40000a38002a3000194c00293c00092c3f505400184000283013f01c001810001a340029203f4044002a340019303f20443f004499514c9941440009340009240a501409e01499835a002b5699725a001a56001a3d002a3a001a36001a35001a3493c15e99615a8ad15699315276814e99214a56414699114200193e00093a00093900093600193200193100193000192e00092a00092900092600192200292100292000185a8a505600184d00184a5580460018453ee04400283e00083900183200083100182e00082900182200082113f01e00181daf945faf645baf2457aec453002b5faeb35bae735a002b57ae5356ae3353002b4fae234b002b47ae1343001a5fae025bada25a001a57ad6256ad4253001a4fad324b001a47ad2243001a3f001a3d002a3b002a3a001a37002a36001a35ac2234abc15faab15eaa415ba9b15aa8f157a6e156a5b153a2b152a2914fa1c14ea1514b9fc14a9fa1479df1469cc14399b14200193f00193e00193d00292f00292e00292d93705f00185b8a405700185376504f6b504d00184b5570473ed04500184300283f00183b00183900283700183300183100182f00182b00282900182700182300282199a01f13e01d00181b00081999901799001500181300081132245c000c58000c5454145098435897e35400084898804463345c7f045089b35489d46c62134c7ee34098345897d45454135c000b58000b5432235098b238002a3498a138001934000838974034000b4855546c32245c98635868e35453605498804497934498645c7ec45068d3547ef344000b447df03498445e983452000b5e65e35a333356000b5232234e7ec34d002a3d982239002a3595c23100193d98113900193594313176404d55304532503d00083955403500083133646c68e34c9783408a2044 16 65535 7 127 11 2047 24 16777215
def cc_3_77 : Nat → List (Nat × Nat) := unpackCursorV4 0x99c1a01007cb71b0d86c361b0ae542a12690481ecf07831980c04b241209048240780600 0x4e0b509bc69937ed026e0ae4d894c9ae2793564b26a00c4d28149bb069378d3a6e9a13b503d55a06b3705726dca64db13c9b52580010626d00a4d8954000a893480526b8aa0005349a3029356550002924d10149a92b93505502780a4d305c9a50a934813268c1e4d102c000838001511adc261f7844 9 511 3 7 10 1023 23 8388607
def cc_3_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0326c0b00b12c0ac6a1a829198e4288a2084610805d34e93040ce2290a01cc521405008c1104001 0x9dc4893b257275caa4ef13c0018313a0052758a24e78149dc4693aa55276ca64e70149d94693ac4d2758924eba349b12993aa5100071a000534001c6800149273c9a4e79249d0469348532738a24eeb449b04b93b4952760b64ea1649d32993a44f274496000c189cd02937855272ca24cf8149c00881560d26fcaa4e09449c908933c052710aa4d48189a6028ed60f556c1ace21540008313860502ac1a4e0034 10 1023 4 15 10 1023 23 8388607
def cc_3_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2a827d67a17246e26e06e06c16825a75a05815805615035005004e14c14c04824804804804614414404024003c201e 0x9ea14400092400094c402044a1445ea12452a1135aa0f356a0e25aa0c256a0915ea0615aa05156a03152a021469ef145a0113ea0013d9ff12e9fe12d76d04d55f04514401d0008199fd0150008119dc1309fb2349b215c9ef1489da140001a480029489f735c9ed1449e60449f13449ec254002a349e51540019340008389f50349f334c9f135000094c9e313c9ea12c9ed0249ec340000a4c9ea1289e60249e534000094c9e313c000b403fa0349f945e9f845a9f64569f44529f235a9f03569ef34e9d134d9ee25a9eb256002a4d001a49002a45001a419e92399e82319e715a9e415600194d0029490019450029419e21399e11319e004d00084956404500084176c03d55c035 12 4095 5 31 11 2047 24 16777215
def cc_3_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3e8a3d460883085e1b635c889900a00384684d01812c2580a0940280408801001842845004308010001000 0x944000b446bd04ca2845aa27456a2635ea2535aa24356a22352a1634e9b034da21249a20241002a3d001a39002a35001a31a1f149a1e14100193d00293900193500293176e04d56004576803d000839a1d035000831a1b13c9db144001a349e3144000934001a349ea1440009249b815c9c415400081809e014a1a344a1925c9ef254a1814ca1713ca1612c9f71449f3144a13044a0b134a1015ca0a124a0d15ca0b248a0a148a0813ca0712c9f735c9f1144000818a040149e3144000934 11 2047 5 31 11 2047 24 16777215
def cc_3_81 : Nat → List (Nat × Nat) := unpackCursorV4 0x8038008007a37a07a07a07a07a06e66646606416406406216206205661fc1e01641411211010e10e00e0026020001000 0x147e5100029251b014a3d2994785102940a51d05ca390994701128dc1e51b02c000838d82531018a235f84c4050894604d28c09a519a4aa3248d46252a8bca351703da2d06b4b4d6a961ab52ba5aa544ad4a657a948aed2894ea5029b49c53280ca5526946a4b28b4885126cca152193ea4127b4804ba8f896b5f04d40408a28c0768ec0d00041900083146a05a8d00ad160140008234548d2864ac4d8150a0228936ed1272dae4dbb489c16980038e000b1a001538001a680010e288c1a000644 12 4095 5 31 10 1023 23 8388607
def cc_3_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4381d4ebaa0e80912137c9f06d19258d604cd3044910440b62c0a1280a0244900d8300c00300000 0x52f124a5f469474572974aa536344a524d94d299299cae531954a622994c24f298096000c18a5c0294945100069a519814a564894b25729249a519014a482880054928c40a523924a300294ac912954ae523134a2f02800392000aa4000554a4c2894740527c4a251e818a39028d820f693c1ad2615c9b72994844f28fc9651e018a3802948e4d291c9a52524aa4948d49052a918a352283d40606b4845100029a51b814 10 1023 4 15 10 1023 23 8388607
def cc_3_83 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f0250b2809403f2df80f817a0bd01d84ec07603909c80dc22f0170088c3c21e00b1058028112089004021430610108080001 0x9bb244a80128a7f124a7e028a7d024a7834d9ba345a8523aa84236a8313aa821366c303da8103aa7c036a7b035a7a034a783509c4450000a5ca7512800095ca7213c40a35c6c3350a8e45ea6045da8d35ea8c35da8a35ca253599f6355a88352a86351a79350a7734da76345002a5d001a59002a55001a51a74249a7324100195d002959001955002951a71149a70141a6f05d0008598ad05500085193d04d8a60456c203d408035a6b254a6814ca66144a6d13c001818a5f014a65134a5e014a6b234a6a15ca64144a5d014a68234a65144a65124a66234a4c15ca64154001a34000934001a34000924a5e144 13 8191 6 63 11 2047 24 16777215
def cc_3_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41d8ba0d50a43406614c0981302604a1941281f326c406784f01e0344680b116014c2043084104200400000 0xa7515400092440c044aa3156a8e155aa214ea0614aaa11469c2142aa013ea9f13da9e12ea9d12d6c504d40b04514c01d000819a9c015000811a95234a94124a93234a99044a94034a9535ca93350a92258001a54a91248a6b140a9a46ca98460001b68002b64a97358002a68001a64a96258a90234a5316ca8e158a6915000095ca7213ca7512c9c135c40a03da8b0359f735ca89034a7845c9c4354002a34001934000838a87034a80034a7f024a7e034a7d0240ab034 11 2047 5 31 11 2047 24 16777215
def cc_3_85 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40570e6953019804b06581242920480630510284142020830407e13d09e025a62c01504a024431c18a1020c0820400200100002 0xabf258abe248001a44ac1368001b58002b54ac0268002a58001a54abd234aa8168a52160aa31549b84549b835ca59244002948000a54aaf148001944001b5c002938001a48a55144000954aaf248002a44002b5c00193840e034aa545ea5245dabb35daba3559f934dab9349ab8345a22341ab725aab6259ab3256ab5251002a4dab424a001a49001a48ab3246002a45001a41ab215aab1159aad156ab015100194daae14a002949002948aad14600194500294193e05d8a905593c04d000849aac0450008416c603d40d035aaa13ca6a154001a34a72154000934001a34a751540009249b714c9f11440008180a5014aa9344aa826ca8e264aa714caa613caa512c9f735c9c1350a72154000934 13 8191 6 63 11 2047 24 16777215
def cc_3_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xad0ab01ac02b008e7a3028a0a2416c75a8260295c94e253804c093004c013004b05242490124049012404318dcc3700bc800bc0000000000 0x1a54002924002a34adf35aade356001a56001a55add23d002a3a002a36adc235002a34ab215eac015da96155a57152a0e14a9e714600193e00193d00292da5712aadb1260029250029246c804d41004500183900183100082900082114e01d997015001a54001924001c54a56130001a54001c5ead545d001b5e001b52002a5d001a5a001a56001a55001a54ad924aad824600195ead715daad14ea54142a0c13a9e413600192e00192d00085900085100184d00184500183d00183500182900182100181d001815002a34002924001b44a6224c002a44ad523cab016ca7016400292ca60128002924aa5120001b44a1824c002a44a1f15c9e215400292ca161280029249d1120001b449d324c002a44a1e15c9e115400292c9d1128002924a16120ad1248001a44acd014ace15cacc150aca238001a34ac9138ac8134001838ac7034001a46001a45abf14da91145a9212dabe12500183d00183500082900082100181d001815a9224aac424600192600192500183d001835000829000821ad034facf34bacb347ac6343001a4f001a4bac524a001a47001a46001a43001a3f001a3b001a37001a33abd14faa914ba90147a6c143a2a13fa1a13b9fb1379dd13300192f00192eac312d00184f00184b00184700184300183f00183d00183b00183700183500183300182f00182b00082900182700182300082100181f00181d00181b001817001815001813 14 16383 6 63 11 2047 24 16777215
def cc_3_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8a16c0ad015981b2034a36900d2009d0f38066c0cb058d13160a24144018409020dd06b48b6802d001a00251e49025874a81100a17121c240c58003 0xb2445fb2245bb1e457b19453001b5f001b5e001b5bb1535a001b57001b56001b53b12352001b4f001b4e001b4bb0a34a001b47001b46001b43aff342002a5f002a5b002a57002a53002a4f002a4b002a47002a43001a3f001a3e002a3d00195f00195b00195700195300194f00194b00194700194300193f00193e00193d00192f00192e00192b001929001923002922001921ac212000185f00185b00185700185300184f00184d00184b00184700184500184300183f00183d00183b00083900183700183500183300083100182f00182d00182b00182700182500182300181f00181d00181b001817001815001813001a34001934002a340029249b815c9f734cafd358002b54afc258001a54ad0234abb16ca771649f915cafb158afa154a03150a141489ca1409b714cacf234a2815c9f2154a2514caf8148af71449c2140ace124acd124acc2349c41549f1144000818af4014acb234af516ca061689f6164af3160aba15ca76154a2714c9f0144001a34001934002a34002924ac92349c1340002a34001934ac8124ac7124a130489c9040af1348002b44af0248001a44ac6234a121589c8150a2214caef148aee1449b3140001848aed044002c64002a48002a44aa6238001a34ab616ca7416400193caa5138001934a60130001a34002b56002b55adf25aad9256001a3daea23aae9236001a35001a34ab715eac115da97155a5a152a1114a9ee14600193da5a13aae813600193500193400292e00292d6ca04d41204500083900083100282900282114f01d998015001a54002c5eae445d002b5e002b52001a5d002a5a002a56001a55001a54ade24aad824600295eae615dab314ea58142a0f13a9eb13600292e00292d00085900085100284d00284500283d00283500282900282100281d002815001a34001934ae434c002a44a61238001a34ab516ca7316400193ca60138001934aa5130002a44a17238001a34a2115c9e915400193ca161380019349d1130002a449d2238001a34a2015c9e815400193c9d1138001934a16130001b64001b4c001b44aa724c002a44ab116ca7116400292caa5128002924a60120001a34001934002924 15 32767 7 127 11 2047 24 16777215
def cc_3_88 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e266c39a06641960e24d8902144850192164019004c612c14b012034411082410504027689c026048c323008c0230088120088001a1801a 0x1b6cb0d368001b64b21360002a6cb2026000196cb1f160acb12025e230aca1300c0120ac9120ac9120b10248b08240ac7010b0f358b07350001b4cb1d348001b44b00340b1c248002a44b1b148001944ac6120001848b1a04425e2380c0138000838b18034002b5d002b55001a56001a55b1724eb0d24ab16246b05242002a3e002a3a002a36002a3200195d00195500193e001939002932001931ac513000192d00192900192500192100184d00184500183d00183500182d00082900182500082100181d001815002b5d002b55001a5e001a5db1424eb0b24ab13246b00242002a3e002a3a002a36002a3200195d00195500192d00192900192500192100184d00184500182d000829001825000821001a44002b44001944b1004425e248002a440c0148001944002a34001924001b5cb1145eb0f452002b4d002b45b0e25eb0d25ab0c256b0b252001a46001a45002a3e002a3a002a36002a3200194d00194500192d00192900192500192100184d00184500182d000829001825000821b04144b03254001a44b08044b04034001b50b0334025e23c002a340c0128001924000828b01024b0945eb07452002b4d002b45b0625eb0525ab02256b00252001a4e001a4d002a3e002a3a002a36002a3200194d00194500192d00192900192500192100184d00184500182d000829001825000821 14 16383 6 63 11 2047 24 16777215
def cc_3_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc019803241e480c90190072006106c201800a98d5281a4034606801cf819f013e02701ce009b033601fce301f0fa21c041c38380020a04000408001 0x2b44002a34b3d034002b5025e238001a349b5138001934000838b38034000944002934b3e45eb3c452b3b35eb3a35ab39356b37352002b4e002b4d002a4d002a45001a3d002a39001a35002a31b36149b3514100193d9ac139001935a1613100284d00284500283d000839002835000831001a44002b44a0715025e238a0a138001934002b48002a34b2e138b2d03400094cb3345eb3245ab31456b30452b2f35eb2c352002b4e002b4db2b25a002a56001a4d002a49001a45002a41002a3d002a3500194d9d11490019459ff141b2a139b2913100284d00084900284500084100283d002835ae435a002b56ad525a001a56001a3d002a3a001a36001a35001a34a5315ea6015aaa3156aa51529b214e9d114aa02146a1614200193e00193d00192e00292d00184d00184500183900183100182900182100181d000819001815000811b6545fb6345bb60457b5b453002b5f002b5bb5935a002b57002b56002b53002b4f002b4b002b47002b43001a5fb5725b001a57b55253001a4fb5324b001a47b51243001a3f002a3e001a3d001a37001a35002a33002a3200295fb4815e00295b00295a002957b3f15600295300295200294fb3414e00294b00294a002947b2814600294300294200193700193600193500292fb2712e00292d00285f00185b00285700185300284f00284d00184b00284700284500184300283f00183b00183900283700183300183100182f00282d00182b00182700282500182300281f00281d00181b000819002817002815001813000811ad1130001b5cb25358001b54b0b350b11348b09340ad0120001b4cb23348001b44b05340acf120acc120acc120 15 32767 7 127 11 2047 24 16777215
def cc_3_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e0e702981228e8905d547501b096c018c963016c85b0148952014804f0d3c04e053024c0128228889c125089012400900210c8012000020 0xb44254b2e2449b512425e238001934b4f05cb43054b3d04cb2d044b5f348002b44b5e248001a44b4e16cb42164b3c15cb2c154b3714c002948b5d144002940001848b5c044002a54002b56002b55001a3d001a35b4b15e00295200294ab2b146b5a136002935ae412e00292d00284d00284500083900083100282d00282500281d002815b4a26cb41264ad523cb5814c00294400292ca60128a40124002920001b64b4926cb40264b5614c00294400292caa5128a9e124002920b3625cb2a254b5414c00294400292c9d11289ac124002920001b54b3525cb29254b5214c00294400292ca161289ff124002920002b54002a34b4f034002c50002a54001a44000954002934002c5e002c5db50359b4e351b3334db4d349b4c345b37341002a5db4b25a002a56002a55002a54001a4db4b24a002a49002a46001a45001a44002a41b4a159b4915100194da40149001945aa514100285d00285500284d00084900284500084100283d002835002c5425e238001934002b5c002a34b44138b4303400095c002c5e002c5db4735db3a359b31355b46351b45349b42341001a5d002a59001a55002a51002a4d002a4500195da60159001955a9e151b41149b4014100292e00292200285d00085900285500085100284d00284500283d00283500281d002815 14 16383 6 63 11 2047 24 16777215
def cc_3_91 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7018c071806006c0017c0a90d5181a2034206781ce819d013a02681cc819900fa71ec13d807a02cc505688a8015001a20340038606020c000030000 0x1b509b6238002a340c0138001934000838b7c034000a44001924b8245eb80452b7f35eb7e35ab7d356b7b352001b4e001b4db7a249b79241002a3d9af239002a35a1623100194d00194500193d00193900193500193100184d00184500183d000839001835000831001944001b44a08250a0b238002a340c0138001b48b72238001934b71034000a4cb7745eb7645ab75456b74452b7335eb70352001b4e001b4d002a4d9d1249002a45a01241b6f239b6e231b6b15a00195600194d00194900194500194100193d00193500184d00084900184500084100183d001835001954001944001954b6c25e001a52001a4ab6b246ad523e001a3d00195600195500293a002936001926b6a12500184d00184500183d00183500182d001825000819000811ba645fba445bba1457b9c453002b5fb9a35b002b57b98353002b4fb9634b002b47b94343001a5fb8c25e001a5b001a5a001a57b83256001a53001a52001a4fb7824e001a4b001a4a001a47b6d246001a43001a42001a3fb2723e001a3d00195f00195bb6915a00195700195600195300194f00194b00194700194300193b00293a00193900193700193600193300193100192700192600192500185f00185b00185700185300184f00184d00184b00184700184500184300183f00183d00183b00183700183500183300182f00182d00182b00082900182700182500182300082100181f00181b001819001817001813001811b67358002b54b3315c002958b66154002950b3e14cb2f144b5016cb45164b3a14c002948b64144002940a07124001a6cb62260b6116c002968b31164002960 15 32767 7 127 11 2047 24 16777215
def cc_3_92 : Nat → List (Nat × Nat) := unpackCursorV4 0x88021047639d806d25b4064259005c2170053254c0530140350013c14f013422b88a8128089c127009c0240c8c123000e003000c0000c000 0xb9215cb87154b8114cb71144ba0348002b44b9126cb86264b8025cb70254b7b24c001a48b9f244001a40b9e148001944001848b9d044b8e36cb85364ae434c001a3ca60238a43234001a30b9b128001924002c64b8d36cb84364001a3caa5238aa0234001a30b99128001924b7a35cb6f354001a3c9d12389af234001a30b97128001924002c54b7935cb6e354001a3ca16238a01234001a30b95128001924001b54001934b92034001c50000a54001924001c5e001c5db93359b91351b7734db90349b8f345b7b341b8e259b8d251002a4da43249002a45aa524100195db6c15a00195600195500195400194db6c14a00194900194600194500194400194100185d00185500184d00084900184500084100183d001835001c54002a340c0138001b5cb88238001934b87034000a5c001c5e001c5db8b35db7e359b75355b8a351b89349b86341002a5da60259002a55aa0251b85249b8424100195d00195900195500195100194d00194500192900192100185d00085900185500085100184d00184500183d00183500182d001825001b44001934b81034 14 16383 6 63 11 2047 24 16777215
def cc_3_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xd203706ae005c00b6056a06d00d38da10d341e6804c8199012e0a580cb00900d20024004585674835346800d001210240030305810b000a180818002 0x924bc545ebc4452bc325a001a56001a4e001a4d001a45bbe242bc215ebc115abc0156bbf152001946001945a0113e00293a0029369d113200192ebbe12d00184d00184500181d000819001815000811001944bbb0440c0124001b50bbc45ebba452001a46001a45bb915abb815600194e00194d00192600192500092478304d56b045001a5c00195c77b13c00092c001828151024001a5c001a5400195c00092c78205c15101c001810bb4044001944bb2044000944000944baf13c00293402512c0009240bf014bad15cbac15400094400092409e014bb345ebb1452001a4d001a4594415ebb015a8bb156bae15200194e00194d00094a0009460019450009440019422ce13e00293a002936bab13200192e00092a00092600192200185a8b405677204e00184d6cc04c00184500184200183a24803600182e00182215101e00181dc9d45fc9945ec9745bc95457c91453c7a452c7635fc7035bc6a357c67353c6634fc6434bc62347c61343001a5fc5f25b001a57c5d253001a4f001a4dbc624bbb724a001a47c58246001a45001a3fb5123b001a37ad2233c5515fc4815ec4315bc3615ac32157c0b156bff153be315200194f00194e00194dbe213fbd413ebd113b00293abd0137002936bc713399b132bc612fbbd12ebb712d94105f00185b8b305700185378d04f78104d00184b57604756a0450018432cd03f00183b24703700183300182f00182b001827001823bb601f15001d00181b000819bb5017baa015001813000811b7725c001a58ba8254001a50b8224cb73244ba7158001954b9326cb89264b7e24c001a48ba5244001a40a08234002b6cba3360ba226c001a68b75264001a60b88354b723449b6234002a340c0138 15 32767 7 127 11 2047 24 16777215
def cc_3_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21a20a01a009e198394292192090155e5214e24453e33e03833803803423213202e21c91441210e20c1063022001000 0x9b6234bdd350000a349b6248a0a148001944001a4ca07128002b5c00192cbe145ebdf452bde35abdc356bdb34ebda342bd925ebd825abd7256bd6252001a4e002a4a002a46001a42a1623e9ad23db521399d313100192d9ff1290019259d112178404d56c0452cf03d2490352ce02d000829bd5025000821bcf134002934000924bd324c002a44b3515cbd213ca1612c9af14c002938bce130bcc154bcf13cbc90149ae13cbcc1340009249a313cbc91349ad24cbce244bcd16cbcb164a1e15cbca13c00292c001818bc8014001b5c001b54001a5400195c001944001a4451b0440c0124a0b248002a440c0148a0813c002934001b5c 12 4095 5 31 11 2047 24 16777215
def cc_3_95 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08438407e37e07647227207206666606606605c55825805805045005005005005004463e33e03a2099023020020001 0x354bf74d2fb014000d12fd934beb05000b34bf34b2fbc18bea051e183d56f0d6fdd5cbf65326d93cbf24b000a18be9052fcd3cbf24d000324bee062fa0143280f55b835bef4f000b34bee4b02fc14bec172fac4cbea0f2fa434be80b00021c000d11b484c418112f943d4180d6ff95ebfd576ff14ebfb536fe93ebf94f6fe13c002ce800b36bf54d400b349b34cafd12ebf14b6fc12c7851355b445155076fb41a00086400218be705af9815be405000211bd35226b540002cd2f8044 12 4095 5 31 9 511 22 4194303
def cc_3_96 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c04e027013809424a02500fcb7c0be01e82f407613b01d80e427203901c0252428010107823c01e00d086802c21600b00484009 0xc1e128c1d124c1c028c1b024c2634ec2534dc2423ac23236c2213ac2013678803dc1f03ac1a036c19035c180349c4254c151489c4450c1335000095cc1014c001b50c3145ec0245dc2f35e33435d001b59333355c30352001b51001b50c2f34ec2d349c2a342c27341c17340002a5dbd8259002a55c16251c1424dc1224500195dbc1159001955c11151c0f149c0e141bb813ac0d136c0c05d0008598bb05500085194504d8b604578703d570035c0a15cc06134c0412cc01014000944bf715cc06154c04154000924bec15cc01154bfd26cc09264c0815cc0714cc05144c0313cc0212c001818c00014 13 8191 6 63 11 2047 24 16777215
def cc_3_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xe03b0b50e62cc198320e02728e01c036150e909109e2382608c0180284500a00e31c0380608820c218011001 0xc3f14c001b50c2e3400c0138c101540009440009240009446d704cc4245ec40452bb924ac3e246c3d156c31155c3c14ec3b14dc3a13e00293a0029369c2132c3912ec3812d78904d57204515a01d000819c37015000811c34044c3546c001c60c33450bfe16cc31158c09150bb812c00095cc1014cc2e340001b5cc2e34c515034000b5cc2e34cc2c35cc2b034c29234c04138c28034c1e034c21124c1d024c1c034c21124c1b024515034 11 2047 5 31 11 2047 24 16777215
def cc_3_98 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa098998098098098082b8017c27067007007006a368168066164164062162060129c2612222011650a6081061003000 0x1b64c0825cc5e254c4b16cc0e164bbf12cc02128c11124c44120001b4ebbe34dc5c23dc5b235c3e15ac0d15600194ec5a14dc5914c00193e00193d515044c2e154c57044c56460c3545c001c50c47168bfd160c3d154000b54c53234c520349b8454c4f3509b825c00095441f034c4445ebfd45dc54359c5135133434d001b49333345001b41c5025dc4e255002a4dc4d249002a45bd6241c4c159c4b15100194dc4a149001945bbf14194605d8b805594404d000849c4904500084178a03d573035c0a154c101540009440009249b613c0029340c012c0008180bf014c4726cc31264bb923cc4615cc4513cc4412cc2c144515044c2e154001944c41044 12 4095 5 31 11 2047 24 16777215
def cc_3_99 : Nat → List (Nat × Nat) := unpackCursorV4 0xee4ec1ec0d6b9dd9829619418488218208017e17e06aa6a06055e15e056442a4204203a4289280261260222128120009 0xc1915400194415d01cbb2014159044c5704dc4104ac2b046c34045c18044c7d03ac7c036be002e9c902251b01ebbb01dc3545ec8f45dc8e34ac8d346001a4dc8c24ac8a246001a45c5615dc4015ac2a156c33155c1715400194dc4014ac86146001945001944bdf13e9c8132bc412ebba12d78b04dc8504ac7f046c7e045c7b04415c01dbb1015c151540029249b815c001944c79258001a54c5016cc1416400295cc78158c77154002950001944a071249b613cc7535cc74354c73238001a34bde14c002944bd813cc72138c711349c2130c4f15cc13154001944bdd13c002934002b5c9c4154002934000818c6c014c6f46cc6e460c6d16c002968002964c6b160c4e15cc12154bdc13c002934bd613cc69138c681349b3130c5c254bd2248001a4400194ca16148001944002940bdb13c002934c65134c5b244c6315cbca238001a34bda14c00294400193c002938001934a16130c4625cc60254c4c16cc0f164bc313cbc112cc44128c4a124c02120 12 4095 5 31 11 2047 24 16777215
def cc_3_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81b23b01b00ae18f08837697607227206e26834ce4c04a14433c43633412c42c02c02c01e71831611411211010e1007 0xc90350c8f460bbc248c9e154c9035cbb4014c9845ec8f45d001a4d001a45c4215ac2f156c9c146c9b145be113e9ca132bc512ebbc12d57504dc9a04515e01dbb3015c2e154001944517044c9845cc45248001a44c5416cc2d16400194cc44148001944c02140c3546cc9616cc5315cc29154bbb148c5205cc28054c8f56cc94348c93344bba258c03248001a44c5116cc2716400194cc02148001944c44140001848c92044c90154c24154c89144c84044c8b234c23154c88134c83034c22154c87144c82044c21144c8b234c20154001934c81034c2e454c89238c88234c87138001934001838c80034c1f154001944517044c1e044c1d044c1c044c1b044515344c84238c83234c82138c81134c1a054c41038c80034 12 4095 5 31 11 2047 24 16777215
def cc_3_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa155402a805481a9014222800d0009f033a0a7404d829b012e11e4f3c807704ea09d4036886d00da018c531806300c2097c12f805e02ba05348004d 0x1c6c002c68001c64cc4460cc3458cc2450cc036ccbf360002a4ccb62409f1340cbd25c001a58001a54cb1250cbc24ccbb244cba128001924001a34cb735c001a480029489f735c002b509f1244001924000828cb2024cb835acb6356cad34acaa346cb525ecb425acb3256cb1252002a4e9d124aa02246002a42001a3e001a3dca315a00195600193d00193500192d00192900192500192100184d00184500183900183100182d000829001825000821caf35cc5c140000a34001934002b5ccad350002a5c001a58001a549d1250cac128001924001c5c002c58001c54a02450002a4ccaa240ca723000195cca9150c5b130ca7344ca625c0019540019340019540c024c001c5eca4452001b4ebc334d001a49ca324100195600195500194eca214dca113ec3e13200184d00184500183d001835001c5f001c5e001c5bce145a001c57001c56001c53cdf452cda35fcd835bcd3357ccc353001b4f001b4ebbd34dcc725fcc525bcbe257cb9253001a4f002a4d001a4b001a49001a47001a45001a43cb0241cae23fcab23bca8237ca523300195f00195bca015a00195700195600195300194f00194e00194d00193f00193e00193b001939001933c5813200193100192f00192b00192700192300185f00185b00185700185300184f00184d00184b00084900184700184500184300084100183f00183d00183b00183700183500183300182f00182b00182700182300181f00181b001817001813 15 32767 7 127 11 2047 24 16777215
def cc_3_102 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03a2e83a0c6701b4ed0b06c0b02398c22188220882116257154941500c830066144410c43000c00 0xb54001954cde468cdd460001c5ccdc458001c54bbf450bc534ccdb158001954001934cd935c00193cc3e130000b5c001c6cbc1468001c64cd7460cd6458cd5450cd235000196ccd41600c013051b34ccd2464bc445ccd135ccd0238ccf234cce138001934001838ccd034001954001b54001954002930ccb468cca460001c5ccc9458001c54002c50cc8158001954002b5ccb8350cc625c001a58001a54cb4250002b40001b5ccc145ccc1350002b48cb7230 10 1023 4 15 11 2047 24 16777215
def cc_3_103 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f018e817ea07d827d807c827c807b8278077683768076017581730567186406608760015f815e035d815d805d015b835a82598248a2214f2081129c12010024 0xcff14c00192cd0e45ed0c452d0a35ed09352d0834ad07346d0625ed0525ad02256d01252002a4e001a4a001a46002a429d123ea0023dd0015acfe156b54139a1813100192d9ac129001925a1612178f04d5790452d203d24c0352d102d000829cfd025000821cfa15ccf4134cfa13c002934002a34000924cfb24c002a44cf916ccf8164b2a154cf713c9d112ca0114c002938cf3130cf413c000924a0024ccf32449e2154cf213c00292cc3545ec98452001a4dbbe24a001a46001a45bfe15ec0215ac3d156c4415200194e00194d9af13e00293a002936a1613200192ebbe12d00184d00184500181d000819001815000811001a5400195458913c00092c001828160024001a5c001a5400195400092c57805416001c001810001944ce9048001a44ce8158cec044429044ce9044ce845000094c42804400094c00092400094c000924ced45eceb452cea25a001a56001a4d001a4594b15ece715a8c5156ce615200094e00194d00094c00194a0019460019450009422d113e00293a002936ce513200192e00092a00092600192200184d00184a58804600184542704400182e00182216001e00181ddb245fdad45edac45bdab457da7453d91452d8d35fd8835bd83357d7f353d7e34fd7d34bd7c347d7b343001a5fd7925bd7125a001a57d68256d66253001a4fd6324e001a4d001a47001a45bc6243bb7242001a3fb5323b001a37ad3233d5d15fd4a15ed4315bd3315ad30157d1f156d1a153d10152001947001946001945d0f13fcfc13ecf613b00293acf5137002936cf11339fc132bc612fcf012ebb712d94705f00185b8c105700185379904f78e04d00184b5870475770450018432d003f00183b24b03700183300182f00182b001827001823cef01f15f01d00181b000819cee017ce4015001813000811001a54cde45dcd6455001b56001b5565c34ebc134acdc34665e342ccb25dcc3255002a3dce2239002a35cb423100195d00195500193d00193900193500193100185900185100184d00184500183d000839001835000831001a5ccdd45dcd5455001b5e001b5d65e34ebbf34acd734665c342cca25dcc2255002a3dce0239002a35cb123100195dca415a00195600195500195400194900194100193dca413a00193900193600193500193400193100185900185100184d00184500183d000839001835000831 16 65535 7 127 11 2047 24 16777215
def cc_3_104 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b0741661b8b686d0581a85502815009c328939203400784d11a02c4504909201c4304600a108600800000 0x1a3c573454ae00054c000a49a2c9b34753268e154d1b2797824b03009268c15c000aa9a2a513454ae00054c000a480015310b42268ca5ad174ad78457b458aee6b946d1428ba264f800a9d001536a032658944bb44896bc804d57a08a2c60740020ce888150008239f6522800a0001534d04289a0695343422508244d0b2914108d00031a67f954001a880039134101a001750d0368141094282d1e4da928 11 2047 5 31 10 1023 23 8388607
def cc_3_105 : Nat → List (Nat × Nat) := unpackCursorV4 0xb405a02b875c0ae05606909402a004d0e584d566a03501612b00521a901480a01500280130498048124011828c0440a201082021 0xd2f154d3d144002934d3a034d3b34ed3934279303d57d035a0813cd3612cd29254d3623400092400094c430044d4245ed40452bc0156d2e155cdc146d3f145d3e13ed3c13dd3813c00293a002936d37135002934a06132c1112ed3512d79204d57c04516501d000819d34015000811001c6cbc4460d3245cbb9268001a64d31258bc216cd2e158d1d15000095cd2f13cd2912cd2c35c000c50d29150001b5cd27034002a5c00095c001b5cd2e45ebc145dd2d35e001b5d001b5c65e359001b55d2635265c351d2b34ed2a34dd28345d26342002a5dd05259002a55d25251d24249d2324100195dc02159001955c39151d22149d21141d2005d0008598c505500085194d04d8c204579103d57b035 13 8191 6 63 11 2047 24 16777215
def cc_3_106 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60502e7833c09c0cd065072808c2440a201082840400a0010007c13e01e04ec12d294089824c022111007842070c10504106002 0xd6246c001c5cbc4450d61358d60354d5f268d5e258001a54d49168d16160bc0154000c54002b54002a54002a44d50148d4d144d5414ad4d14679503d581035a0b35cd4f138d54248d18144000954d15144d50248d4f2440c035cd4d13839a034bbf45ed1645dd5c35dd5b355001b4d65e349001b4565c341d5a259d59251002a4dd5824ad57249d56248d55246002a45002a44d01241d5315ad52159d4c156d5115100194dd4e14abf4149bf0148d4c146001945c4414194e05d8c305594b04d000849d4b04500084179403d580035d1e154d4713c00094cd4715cd2f154d29254000924d4926cd2e264d48154d4614cd45144d4413cbbf12c001944d3b13cd3a02cd2c144d3913cd4104400094cd3d13c 13 8191 6 63 11 2047 24 16777215
def cc_3_107 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01c08b08ae1ae09aa9819809429219209209206195e15a25a0581580580542521257240129120120009000000000000 0xca6144cf2238001a34d0814c00294400193c0029380019349d1130001a5ccf725000195c0029580019549d1150d0713c002934caf134001b64001b54d5226cd22264d7a15cd48154bbf12cc02128bf4124bc1120d6c144d6e144d77044c3f134d7845ed76452d5325ed5f25dd31255d19252001a46001a45d0023ea0e232001956001955d7514ed7414dd73145bb9142d1912dbb912ad5e126d72125bf012479604d58304516902dcea025001934001936001935d6e35cd6c35cd6b034001b40001c5ebc345d001b5e001b59001b52d70351d6f350d6d34ed6a34200195ed6915dd4c14ed17142001936001935cfe12ea0c12200184d00184500183d00183500181d001815d5126cd21264d6715cd1c154bc313cbc112cc44128c39124bbf120001b5ad65356bbe34e001b4d001946001945001936d64135c59134 12 4095 5 31 11 2047 24 16777215
def cc_3_108 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c23c01bc2bc0bc0bc0bc0bc0b25ae2ac198a65a5e35c15a14a84a048146144130a2e12e02a22a01a818114214000a 0xd9f234d9e138d96034001a44001a4451b044d9a238d99234d98138d97134d9603416b01ccec014ce9348d7714ad6b146d4104ad2704616b03ad93036d0d02ea1302251701ebbb01dbc545eda645dda534ada4346d7625ad6a256001a4dda324ada0246001a45001a44d4015ad26156d9d146d9c145d0c13ea12132c9812ebba12d79704dd9b04ad95046d94045d9204416a01dceb015d0b23c002a34002924002934001944d90258001a5400295cd8f158d8e154002950d0a13c00293400194c002954a0b230d8c35cd8b354d5a16cd24164002948a11140d0513cd8a138d89134a06130001944002b50002a54d8746cd86460d8516c002968002964d84160002938a0f1309b512400295ca0813cd82238001a34d5916cd23164d0914c002944d0113cd81138d80134a03130 12 4095 5 31 11 2047 24 16777215
def cc_3_109 : Nat → List (Nat × Nat) := unpackCursorV4 0xba13700ae005b81b7016a0ac81d881af055c0648e23cb3d147a00f401e803c0246647c20b0916002c0054086090c0014081c18203040008000020000 0xdc0354db9348002b44001a4ca16248002a44001a40dbf128001924001a34001924dbc350000a34001924001a48002948001944001924002b5c9c13509b724cdbd35adbb356dba34edb9342db825edb725adb6256db52529b224e002a4a002a46a16242001a3e001a3d00193d00193500192d00192900192500192100184d00184500183900183100182d000829001825000821de445fde245bde1457ddb453001b5fdd735e001b5b001b5a001b57dd3356001b53001b52001b4fcf034e001b4ddd025fdcd25bdc9257dc5253dc324fdc224bdc1247dbe243001a3f001a3d001a3bdb4239001a37002a35001a33001a3100195f00195b00195700195300194bd6314a00194900194700194600194300194100193700193600193500192f00192b00192700192300185f00185b00185700185300184f00184d00184b00184700184500184300183f00183d00183b00083900183700183500183300083100182f00182b00182700182300181f00181b001817001813da6460d1b258001a54bbc240d5c16cd2a16400195cbc1158001954bbf150001944bc445eda645dd7825ad6d256001a4ddb124adb0246001a45d6215dd4215ad2b156d3215500194dd4214adaf146001945001944d0e13ea14132c3512ebbc12d58604ddae04516c01dced015bc445c001a4cbb9240cd1144bc546c001a6cd4426000196cbc1168001964bbf160d5b15cd28154bbb140da656cdaa348da9344bba250d5e248001a44cd9144001848da8044da2244d9a044da1234d9f134d99034001a44d9e144d98044da2238da1234001838d97034 15 32767 7 127 11 2047 24 16777215
def cc_3_110 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40e21c6ec60c41c4091a8e18c18c059a5615604a64a04a03a83a0362341248221220220166160068041002000000 0x51734cde0564dd946cdd5464c9845c001b4cc44348c3c344001b40ddf238dde234ddd138001934001838ddc034000b54001c5e001c5ddda359dd935133434dbfc349333345c44341002a4ddd8249002a45db524100195d00195500194d00194900194500194100193900193100184d00084900184500084100183d001835000b5c001934001c5e001c5d33435dc02359333355c3c351dd6349dd5341002a5ddb7259002a55dd425100195d00195900195500195100194d001945d6513a00193600185d00085900185500085100183d001835002958002b5c001b58dd2354001b50dd1158001954dbd348002b44001a4cdb7248dcf244001a40dce128001924002b44dbc248002b4cdcc46cdcb460dca36c001b68002b64001b60dbb238002a349b7344dc825cdc7254001a4cdb5248dc6244001a40001b4c002b489b2344001b40dba248002a44dc4138001934c63244c6535cdc0240 12 4095 5 31 11 2047 24 16777215
def cc_3_111 : Nat → List (Nat × Nat) := unpackCursorV4 0xd207a4033c1e780cf01980f2c0e580c8077c2ae825c819d393a02740470f870f021a000c0007f02fe01fc03d0559421d2c3010581031002080008000 0xa4314c002938dfc130dfa144dfd13cdf7014a4213cdfa134a4812c000924a3713cdf7134a3112ca4124cdfc244a5723cab016cdfb15cdf9154df813c00292c001818df6014001b6c001b64001a6400196c000924001a5e001a5d001a55df3252bc324a001a46001a3ead5232001956001955c3c14ebc114acdc146c02142aa013e00293a002936a6013200192edf312d00184d00184500182d00182500181d000819001815000811001a56001a5500195e00195dd1914adf1146df013ea571320019260019250009246e804d44004517301ddec015001a6c17323c00196c95613c00092c00182816e02400196cdec13c00092c43f05416e01c00181043c0440bf014000954de914cde81440009240a5014001a5ddec25a001a56001a5500195e00095a00095600195279c14edeb14a59c146dea1422d413e00293a002936de713200192e00092a00092600192295105e00185200184d00184a59804600184543b04400183a24f03600182e00182216e01e00181de5e45fe5c45be5a457e56453e5535fe5335be4f357e4e353e4b34fe4534be41347e3e343001a5f001a5ddf425bdef25a001a57e34256001a55001a4fd6624b001a47c5d243001a3fb5523b001a37ad423300195f00195e00195de3314fe2a14ee2714bd1014ae26147e19146e0f143be3142e0e13fe0313edff13b00293adfe137002936df5133a2b132df412fdf212edef12d95805f00185b8c905700185379a04f6e704d00184b59704743a0450018432d303f00183b24e03700183300182f00182b001827001823dee01f16d01d00181b000819ded017de6015001813000811c96354c3534cc3f134dda46cdd6464001b4cc02348bfc344001b40de3138001934de0450c9e36cc9045c 15 32767 7 127 11 2047 24 16777215
def cc_3_112 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d40d02cc2c8291c9008848808808428408028007c26a96245e25c15a15a058154254054052150115e1021000a3005 0xe1e124e1d024001b40e1c240000b40443034001c5e65e45a333456001c52e2535ee22352d1434ebbf34d002a4de08249002a45e21241e2023de1f235df115ae1b15600194dbc1149001945c11141d1c139c5e131e1a04d00084959c04500084179d03d599035e1814ce15134e1312ce11014bf614ce15144e13144000924beb14ce11144bfb25ce17254c4b16ce1614ce14144e1213cbbf12c001818e10014e02148a41140002934df012ca59244e01148000a349b62349b6238001a5ca0712800194c00192ce0d35ee0c352e0b34ae0a346001a5e002a5a002a56001a52e0924ee0824ae07246e06242aa523ea4123ddf015ae05156b56139a6213100192da9e129001925a601216e904d4410452d503d2500352d402d000829e04025000821dfd134e0112ce0113c002934000924e0224c002a44b4916ce0013caa512c 12 4095 5 31 11 2047 24 16777215
def cc_3_113 : Nat → List (Nat × Nat) := unpackCursorV4 0xb64b60b41b21aa4a81a80a42a40a027376c36c06c06c06636416406215e22ba2812611a61241010e10c1044021020001 0xe0613ce40138e3f1349b3130e1e134e1d034e3c234e1c144001934e3b034001944e38350a5612000182d001825001c5edf345d001b5e001b52e3d349e3a341e3924de3724500195ee3615de3515c00194e00194dd1713ae1b136e0512ea5412200184d00184500183d00183500181d001815e29158bfb150cd7144000b44e31234e300349b73449b724c000b446ec04ce3245ee2f452001b5e65e35a333356001b52c4434ebfb34de2e24de2d245002a3de2c239002a35e06231d67149c0814100193dc39139001935c0213179e04d59b04579c03d000839e2b035000831e18144000924e2925cd14254d1923cd5116ce2813cc4412cbfc15cd14148e17140df112c000b48e1e144e1d044e24234e1c154e13138e230349f12449f1340 12 4095 5 31 11 2047 24 16777215
def cc_3_114 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9150291520a2344271cb37dad65a0b13620c0578a96430805001a6322640c09622c0328600c010802000000 0xe28258001a5400195cc44158001954bbf150e3214ce25144e3d264e5d144e5b16ce3c254e3114ce24144e3b154e3004ce23044e59348e58344e3a264e12248001a44e2f15ce2215400194cbbf148001944c44140001848e57044e39264e00258001a5400195caa5158001954002950e0d13c002934001a30002948a5a140e54134e38254001a54e5246ce51460e37254e5016c002938a58130df8238001a34e0c14c00294400193c002938001934aa51309b714ce2e15ce2015400294ce4d148e4c144002940001954a071249b613ca0a12ce4a36ce49364e48238001a34e0b14c002944e0813ce47138e46134a031309f1144002934000818e43014e4415c002958002954e42150e2d14ce1f144e0a13c002934 11 2047 4 15 11 2047 24 16777215
def cc_3_115 : Nat → List (Nat × Nat) := unpackCursorV4 0x9505280650049818b111406280440288010021fc0bf017d02fa01e81bd007a00f205bc537806a0ad205a4032846500c80590031026200c2055c50057 0x1b44e7c148001b4ce7c350e7f46ce7e460e7d36c001b68001b64002b60e7b138001934001a44001b40001944e7946ce78460e7726c001a68001a64e7626000192ca0c120001b40002b5ce7145ce71350001b48e6e130e6e35c002c6c001c68001c64e74460e73458e72450e7036ce6f36000194ce6d140e6625ce64254001a44e62128001924001b4c9c4254001924000828e68024e663509c4450e64340e62350e6b46ce6a460e6926c001a68001a64e67260e6525ce63254e61128001924001c5f001c5edf245d001b5f001b5eed035dec735c001b5b001b59001b57001b55001b53001b52ec5351ebd350eba34feb534beb0347ea1343001a5f002a5d001a5b001a59001a57001a55001a53e9e251e9724fe9124be86247e80243e7a23fe7523be6c237e6023300195f00195e00195d00194f00194e00194b001949001943e3414200194100193f00193bd6813a00193700193600193300192f00192e00192b001927001923ad612200185f00185d00185b00085900185700185500185300085100184f00184d00184b00184700184500184300183f00183d00183b00183700183500183300182f00182b00182700182300181f00181d00181b001817001815001813 15 32767 7 127 11 2047 24 16777215
def cc_3_116 : Nat → List (Nat × Nat) := unpackCursorV4 0x81a7e17a27627607607226666606225e25e05c146b4604224203c33c038238032332032014f1401211200e20c1006000 0xe9435ae88356002a5ea6025aaa3256002a52ea024ee7624ae9f246e67242001a3e001a3d00193d00193500192d00192900192500192100184d00184500183900183100182d000829001825000821002920e9a148001944e99148001944e9a35ce99350e9d46ce9c36ce9b360e39150e98148001944e93128001924000a34001934e93350e9646ce95460002b6ce94360002a6c001a68001a64a60260ad9130e92128001924e9035c9f7350e8e35c9c1350e38140e8c35c9f7350e8a35c9c1350e83240001d6c002d68001d64aa3560e8f36ce8d360e8b35ce89350002a5ce88250e8224000196ce87160e37140ad8120e83354e83340a56120001944e8546ce84460e82354e8126c00192ca54120 12 4095 5 31 11 2047 24 16777215
def cc_3_117 : Nat → List (Nat × Nat) := unpackCursorV4 0xea349b23071808034001f04f807a0b425904c8064030093928464009d0cd066803011800a8654026113009804421828030000000 0xe6625cec0254e62128001924001828ebf024ebb34fec434bc30347c86343e9b24fe9524be89247e84243ec323fec223bec1237ebe23300194f00194b00194700194300193f00193bd6f13a00193700193600193300192f00192b00192700192300184f00184b00184700184300183f00183d00183b00183700183500183300182f00182b00182700182300181f00181b001817001813001b40d6e148001934ebc46cdaf36cebb36000194cd17140d6d138000b44eb7148eb7350eb946ceb8460bc036c001b68001b64c02360e3d150eb6138001934000b5ceb2150eb235ceae340001d6cbc1568001d64c3d560eb435ceb3350ead34000196ceb1160eab238ea9234ea7138001934001838ea5034ea4034c2e450eae150ea3034001b4c0c0140d6c138eab35cc89350ea935cc88350e3c140ea735cc87350515340ea4040ea535cc80350ea3344e3b040d6b038eaf46cc86460ead454eac36ceaa238ea8234e3a150d6a148ea6138001934001838ea2034 13 8191 6 63 11 2047 24 16777215
def cc_3_118 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b868b808b018a8188057d167a067687768076807582689a40513f812ea22e802e802d032d002b042b002b002b00162a158101a8010100020000000000000000 0x1a4cadb240adc230aa014c002938edc130edd13c000924a9f24cedc244a71164edb13c00292c001a5ddf325a001a56001a5500195e00195dbfc14ebbf14acd7146c44142a4313e00293a002936aa513200192edf312d00184d00184500181d000819001815000811001a640019648cc13c00092c00182817502417323c001a3400196400092c17b03c17501c00181000095c000924001a5d001a5500095e00195a0019560009527a114eed614a5a4146ed51422d713e00293a002936ed413200192e00092a00092600192200185a8cb05600184d00184500182e00182217501e00181df2e45ff2d45bf2c457f28453f2735ff2635bf23357f22353f1e34ff1934bf15347f11343001a5ff0c25e001a5d001a57001a55df4253def252001a4fd7924bd7124a001a47ca0246c5f243001a3fb6923eb5723b001a37ae0233ada232001957001956001955f0b14ff0314eefd14bd3314aefc147ef5146ef1143c36142ef013fee513eedf13b00293aede137002936eda133a9b132df412fed912edef12d95905f00185b8ca05700185379f04f6ed04d00184b5a104744a0450018432d603f00183b25203700183300182f17a02d00182b001827072025001823ed801f17401d00181b000819ed7017ed3015001813000811001a4465c45ebc145abc0456334452daf35eeb935aeb4356eaf352001b46001b45002a4ded1249002a45e76241e7f23de79239e70235e6b23100194d00194900194500194100193d00193900193500193100184d00084900184500084100183d001839001835001831ecf13cece134eb212ce7135cecc354e6e138001934eaf34fecd34bd2d347daf343e9c24fe9624be8b247e85243ecb23feca23bec9237ec823300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300184f00184b00184700184300183f00183d00183b00183700183500183300182f00182b00182700182300181f00181b001817001813001a4cebb45eeb845aeb3456c8645233435ec0235ac3d35665c352001b4e001b4de7e24de78249e6f245e6a241002a3dec6239002a35e6723100194dd7014a001949d6f14800194600194500194100193dd7013a00193900193600193500193400193100184d00184900184500184100183d000839001835000831eb712ce7c138001934 16 65535 7 127 11 2047 24 16777215
def cc_3_119 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21c47b86b61b41b40b21b20ae27ba7a07817616c56065e15e05c15c05a15a05815615415211bc1621601221200e2007 0x924f0225cd3f254d22164f0014ceff144efe13cc0212cd19258001a54d73248c3c15cd3f148ef3140d2c34c000b50002a4c000b4044d03433445e001c5a001c5665c452efb35aefa356d3f34ebc134d002a4dee9249002a45ef9241ef8239ef723100194dbbf149001945c4a141d48139c60131ef604d0008495a40450008417a303d5a2035ef414c000924c3b25cef3254c0f164ef213cbc112cadd240001a3ca57230ee4148a9f140002934000a34eee350a08234001a54a082409b512800192ceef35aeed356eec34eeeb342002a5e001a5a001a56002a52eea24eee924aee8246ee7242a6023ea9f23db58139aa713100192da40129001925aa51216ee04d44b0452d803d2530352d702d000829ee6025000821ee314cedd134ee313c002934002a34000924ee424c002a44b41164ee215cee1154ee013ca6012c 12 4095 5 31 11 2047 24 16777215
def cc_3_120 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc8ca1c81c61c41b0aae1ae0ae0a26a019c29c088a8808808048005d25064e14c14c04a14a04a046209f042040002000 0xf21248001a4400294cf20148f1f144002940eec13c002934001a5400195c002944a0a120f1d36cf1c364001a3ca0e230f0815cef8154ee913cf1b138f1a134a06130002924001a5cf18250f1715c002958002954f161509b512400294ca0813cf14238001a34f0715cef7154eeb14c002944ee713cf13138f121349c213000194600194500183d001835df345e001c5d001b4df10345001a4af0f249f0e248001a46001a41001956001955001946f0d145e3514400184d00184500183d001835d74258d72248001a44f02158c3b150cdc144000b44c2c35c002a44000b446f104cf0a45af0945633435e001b5a001b5665c352c0234ec3b34df08249f07241002a3df06239002a35ee7231d7514ad7a149ca1146c4614100193df0513abf4139bf0138ca1136001935c441317a404d5a30457a103d000839f04035000831ef4144f0113cf0114cd3d144 12 4095 5 31 11 2047 24 16777215
def cc_3_121 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7016a0ab445601aa055206a4050889f053c067804e819c0336064c421513c0c6820b0416002c00520c7c50e0313122600441030b030602080008000 0xf3e248a0d144f41358002b54001a5cf40258f3f254001a50f3d128001924002a54002b54002a54001a30f3b468f3a460001c5cf39458002c54001c50f38258002a54f34254001a349b8454f342489b825c001a54f36358002b54f3526cf33264001a5cf32258f31254001a50001c5fed945e001c5df8835ff8735bf86357f7d353001b4f001b4d001b4bf78349001b47f73345001b43001b41f7125ff7025bf6d257f6a253001a4f001a4d001a4b001a4af65249f4f248001a47001a46002a45f45244001a43001a41f4223ff3c23bf37237f3023300195bf0c15a00195900195700195600195300195100194700194600194500193f00193b00193700193300192f00192b00192700192300185f00185d00185b00185700185500185300184f00184d00184b00084900184700184500184300084100183f00183d00183b00183700183500183300182f00182b00182700182300181f00181b001817001813001a5cd19250d78248eac154d42148c42140ef2248001a44f0a15cefb15400194cbc1148001944c02140001a6cefe26000196cbc1168001964c02160f0914cefa144d77148d41048c41040f2b348f2a344d76258d72248001a44d40158c40150ebc144001848f29044adb258001a54e81154adf240edb238001a34eef14c00294400193c002938001934a60130eee13c002934f2546cf24460001a6cee0260ade23000196c002968001964a60160eed13c002934001a3ca57230e9d134002934002924002934 15 32767 7 127 11 2047 24 16777215
def cc_3_122 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0791bc81e40ee17703b81dc0ee07217901c02e0070037050ac84042020830018004002000fc17038cb05822c00a3020c082001 0x14168e3d811a7af938001a680030e3d781a7ae35cf5b6a1eb2533d60a27ab92c001831eac053cf894000d24f514b9e68953d8da7fb134bf6168febad0ead127d7424bf5a48feaa90fd511ffa9a3bf5246fea08cc006a7800d4bf0e29400351c006a3000d43001a7e0034ec0069b800d33001a5e0034ac00693800d2300189e00312c00623800c4300187e0030f40061d800c3700186a0030cc00617800c2b00184e00308c0060f800c1b00182e00304fd2d187a4024f48469e96d13d292e001654f49250003490006147a3824002e9e005d2c00ba3801743002c9e00592c00b23801643f4e47fe9a8efd311bfa3233001a9e00352c006a3800d43001a7e0034ec0069b800d33001a5e0034ac00693800d2300189e00312c00623800c4300187e0030f40061d800c3700186a0030cc00617800c2d00185600309c00612800c2300183e00306c0060b800c13001cb0003d7000bac7a2354001ea1e8696000b2a000e34f3e2700034d000692000e54 13 8191 6 63 10 1023 23 8388607
def cc_3_123 : Nat → List (Nat × Nat) := unpackCursorV4 0x981624f8902240870a1c06f61b816e01b026c0149a5009208450d0c24108ec63a04e022f24b422a0ca4128040a6020000200000000000000 0xf7f354f7b348f76344f5e148f47144f85464f7a458f75454001b5cc44358bc2354001b50f5d258f46254f83238f81234f80138001934001838f7e034000b44f7b034f7c45ef7a452bfe35e65e35a333356c44352001b4e001b4d002a3df79239002a35f3223100194d00194500193d00193900193500193100184d00184500183d000839001835000831000b5c001934f7603465e45dbbf459333455bc2451001b5e001b5df7734ef75342002a5df40259002a55f7425100195d001959001955001951f1014a00194600193d00193500185d00085900185500085100183d001835aaf248002a44001c5c002c58a53454001c50f69258002a54f72148001944ae8358002b54e50254f5c248002a44f5b248002a44e5446cf6f36cf6e360f6c250f5a248002a44002a44f57248a55144f6c364f68358002b54001a5caa5258002a54001a50f6b128001924aaf148001944000a34f57128001924001a38001a40f6935eae835af5a356f68352f4334ef4134af38346f36342a5325e002a5a002a56aa5252f6724ef4024af66246f32242001a3e001a3df0f15a00195600193d00193900193500193100192d00192900192500192100184d00184500183d00183900183500183100182d000829001825000821f64148001944 14 16383 6 63 11 2047 24 16777215
def cc_3_124 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6076c02d805a02b401640aa44d1869c0f38026c0cd8099053006600490692012402342b4a41c9a3408405068309080e081c00282050006080410001 0xf9c1547cf8963e68051356250f9c1244d10943e68491354470f9e2347ce8b63e6c5914402b8bda14c000c9e000a061f32028002b5c00152e1ebc93000147800283816d01a000ad700056a8002a5c00051e1ed81705b40580028207ca822000a911f26088000a4400052206e08f0001468f90128000c920970091f1c2b8f8d1540004a200024d013c028f9445e7c9229000ad3400568a95d25e7c892d236c959f1e4a4002a4e001526800292800148c002a45000522000a90800547c000a3a00051b000a8c800325a17d129000c92be304840050b48d40563d3027000a134de8098002845001421000a0f80050642da02e001416800a0681c202d05345f827a2f413516e0968af047453818229000ad7e05c6b6002b578161a9800ad3c00569afba34b7d59a5000ad1e05268c002b4581312fc07097a02e4b700a25a80312bbf8c959fae4a6fbb252001527800a93800549afba23f7d891f3eac8f5e602bef1115b7300abb8f854db7c29ed7b14b6528a3b18450d72827e00293b00149bab844cdf5425e00192d7d4095be844a5f4024e0019257cc091a66c4852b40be00285b46982b800a14cf8209e7b504d00142596d011cb5008a00284300141f800a0ec00506e0028337cb8178b640b40050560008297cb013be2c0940050460008210be00f800a06c1c002e0028137b212434605100038b8bbf4585ff22a0007141ef86b0f773547b192c3d38951f1229000194472d9aa3d88961e9a4a8e5d46c7c29a83d84921e98488f4b2447bf81a282c921f08488f822480015223d7c921e92488f48134 15 32767 7 127 11 2047 25 33554431
def cc_3_125 : Nat → List (Nat × Nat) := unpackCursorV4 0x851c2820c4d5966232858c4c415f1ae89702b805b0a0e90408203f11f04f4260d2b295049c64e027013048c644121081f8006000 0xa446fa04c456044fbd13d456135fd625efd525dfd424efd324dfd223efd123dfd023c00192dfce12afcd129fcc128fc81260019250019249b31217b904d5ab0452de02dfc502a000829000828fbf026fbe025fbc024000821002c5c002c54002b54002a5c002a44002b4452404425e23425e248a0a148001944a07128001924002b5c000a34fb945efb8452fb735a002b56002b4e002b4d002b45fb2342fb625efb525afb4256fb3252002a46002a45002a3efb223d00192d9ff1290019259d112100284d00284500282d000829002825000821002a44faf04425e234002b50fb045efae452002b46002b45fad25afac256002a4e002a4d002a36002a35000a347b804d5aa045b7925cdb924ca1623cfa9138001934f9f124fa923c9aa230001934fa6044a0b248001a449b5148001b5c001938fa745efa5452f1425ae61256dbf24ebca242b9523e9d2232fa415ef1315afa3156e4015200294e00194a001946002942a0113e00193a0019369d1132a1612e9aa12d7b704d5a904517e02d0e202517d01d000819fa20150008119ac23c00192cf9e120 13 8191 5 31 11 2047 24 16777215
def cc_3_126 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0b00c0300b8ae0b0a398c203801d37418558960491204090040100298a028064180601806018006 0x3f7d2a000634fcb4b9fb6953f112e7eca54fd56d9fc2d93f812e7ef24cfdd479fb84a3f6892001428fd8048001953f2c927e2024000c89f94493f0c12000634fcf251f92493f1c147e102432907ab5a0d7f3d1e000d24fc6051f82091ee81ead6035fcb2b9f94533f249e4da92c001831f80053f1d1e7e3128001a484b8093f10ae7e194cfc22780014b3f040c7e0014 10 1023 4 15 10 1023 23 8388607
def cc_3_127 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c146023010c386043021030027e0bf01e84f017803c01e00f007023801c00b4b5a02d01584ac05602a054821640a00110002000 0x8001ae3ffc0d1fbe470ffd1347fe01a3fc80d1fea248ff10247f801a3fd4491fde04851e0347f90943fc4491fe0050fef0247fd1a73fe4d35ff0474ff72367fb09d3fd04d8f7807aff303a7f701b3fb40d5fd8068000a5c7f492627105500056a100545e7eea2ec00cd786686ba002b591999aac010d480056a2002b508019a74004d25ffc684ffb3417f59a0000a975f6a4b2002a557f5128bfa0925fce482fac23a7f311b0006575e262b20019557f28a8bccc535cc628afe405d00042ca36c1540010a295e04d46b0229eec0f4b5c06afe225c7ef91e3f6c491fb2048000a44 13 8191 6 63 11 2047 25 33554431
def cc_3_128 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1ba183c8017c27a17056466216015a35a05815425214e24e04c14c04822142002001e11070c20a1062041002000000 0x26e05708ba06901845e7eaa2ec094d660446a233434d0015a48cccd14005683021259810128800a93603e492002a457d9920bcd4575cca2aa00194d80f0a48006515c8028295f05d46c02aa57413400109301d0450004209ef80f4b6206afe22547f492a000291000146825e23c4da894000649000105025c02480d9b64014d91f5a69901a25c80c92640608f200048851e14480112a000a91202a08901324c0015a84008d004bc470fe925400052200028d00014886ff04c80b22f4051149f5a69501234680892b401495602049d00f24d80711f40348f400325b00c129000c92a708484f7a09a5b004517181680020a601604a00082180402240251b00058c10074507eb1364014961fc24a0fac23c00052e3fa4932004680002b5c8011a614780d00016b900234c 12 4095 5 31 11 2047 25 33554431
def cc_3_129 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41d40cc4c63c41c21c01be1bc1ae7a64a41a408eb55d5404294203093003001ab181142086080080080023020001000 0x3fd451207c468ff415481e89a40d80d1fe64a8002a442900223fc8511fe228851e3447f80a23fbc1120744710392347f70aa40544e207026903703881b01a3fb49500054882e602c7c98120b8851205029b01514a7ff8a34020515fd828903313a81909b14904b9f5e25afa60194e4808c02517a08a8ba002b4d8221a5410cd1800568b02725d80a12d3ff895a00e4aafeb254001526c05092a08248c002a450015223ee08f9f5c47b03f14a81e0a33e944a53902427bf04d81d82540d411a06808b031044172816be480960346b902f3548109363fa0991f6e498fb523c80c11c407c8d1fba460002c647f01ae40b4d520404d8fe72647d991e3f748e1fd44690182300015a73ec8d360244b4fe625600152740ac936054498002a3e00151eb7004f594e26a51e14480112a40a011204e8c100945c001628406c9a1faa4c10112540005aa40904d2046068000a54 12 4095 5 31 11 2047 25 33554431
def cc_3_130 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc13940b240e401b8217002d815a02963c9335200a283440288010c0999030064e249c0128225004608801890e1200220438185040a00061c0c00003 0x10644647dc22e418cd720c4470002a3483089c41804d000507105f03400152a000a8d00054a825e24c00162f417514800569cfb734d00152b000a95400549d05c24d82d91f40488c8005293059141001426800a11400507a002835000d24000a5213ee6b8001b5082c9ad000ad59e304b4e6d25667b92532a4918005474002a3682c0af3c5856a0ae2ace42152000ca7274452940428c001942000c9f000a4e800526c001932001497000a4b400509a002845001414800a08400503a00081900140a80020440058be002c5e00162dc1cd1680058ae002c56001629c1c514a0d86bf06a35b8329abc178d4c00569e002b4e7d89a6800a97c0054b705a25a00152b800a9580054a6002a4f001527000a93400547e002a3e00151d800a8e4005467029232001518bcdc57de2a2b6e6c1577208a9800a53c00329a00294b0014a4800a51c00328a00294382b0a0b7044fdaf8276ca8137631099800a4bc005256002927001491800a17c0050b6002857001429800a13c00509a00284b000424800a11c00508a002843000420800a0fc00507a00283b00141b800a0d400506600282f001415800a09c00504600281f00140d800a05c005027046350822a303ec0d220a84a904635c7ca812413917a08a8ba002b4d0015a2c05896a0064ad052246828922bee48f9f6047afa71294e509096cc1360a008a2e702d7ca012c00895000548852004482722e4064d2000568902526c800932000a932030490002a447ee92040251b20984d902415c7fe8aa3ebc9220462b8ffc154822ab63eb8d61fbc690002b448111363fec990005498fdd2480015224060902094291049144001424412011208c4a8ff825482112240e8111fee4a8002a3481f09a40e40d20048a904223800151a41004e207a26800283881c01a3fd8952080489037044 15 32767 7 127 11 2047 25 33554431
def cc_3_131 : Nat → List (Nat × Nat) := unpackCursorV4 0xda03ae0f580eb00d503a40f4016702ac44bb3d700a01c3f0236906c00c821900320040487810c0618002c085800b0004240800081010002000400001 0x41ec52000568907a25883f022119c1120f608907a4500005261198110001498000a340004a600024d20fe8bd07d45283e1ad000ad5800569a002b454b212f41e49691ca4ad078252000527000a934001498002a4a001523000a914001484002a3e00051d00028d800546400192d0c009480064960ee24200284d001425171811800508a46504400141f000a0c85d205c00282d890a2fc47117a2368b711a45788b229c4011480056bf0fe35b87b1ad000ad5e1da6ad0eb3530015a7c3a0d3800569a002b470015a2bee8d0df566850e225f86892f432896e1744b50b725785412b428c94e1324a4002a47001523000a915f7447f09823e7d591ebcf057de322b6e751577228a9b70853dafa296cab1476320a1ae584fc005276002937571099c2544bc00325b09212b843094c21449c00324b0821234fe090a58017c0050b68e10570014299f3413cf8409a00284b2e282396d411400508600283f00141d800a0dc00506708102f174016800a0ac00105308002783b012800a08c00104217f01f00140d839005c00502600295483822ec1a11540056ac002b5532e1a73ed4d2a0dc68c65e34200152e800a95400547a002a3900151a800a8c5e762bae73155000c9ec1d04e400326af1613100142c800a14400509a00284500141e80020e400506a0008310014ae41bd1760ce8aa002b5e0015ae9978d39f6669506934632e1a1000a9760ba4b4002a5600152a800a950005492002a4100151ec1748e8005472002a3600151a800a8d0005462f3a15d7390aa80064f60e4272001935721098800a1640050a200284d001422800a0f40010720028350004188002d500054a9070468837a30000b1720dc8b0002c547d9a283ee4d320da4b0002a5400151a41acd700054790122300005ae000b1b1f6a8d0002c64834a3041a11620ce8a106435000153641989804bc46052434c 15 32767 7 127 11 2047 25 33554431
def cc_3_132 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe07d0be03f00f41684a8313829c0471e381142841c202082fc27e03e05f00f027803b05c06dc12f0140ca004c11c2881808e001 0x4278970001498000a3400052611ac1121446b50a03567db12f427c9760d248d09d24580f91f42708f400325b09b129000c92a80c484f8809a5b804517601680020a613404a000821804a2f413914800569afb234a0015a3000ad15fac4bcfdd25a80892b406094800549c002a4d00151f3ec88f400325a9ac129000c92a85848400509a00284500141680020a400504a00082184a094000649212e4d90962645b792a32b49313a2479093138000c9a425097210824909323c4ff11800064d211408908915484802242305321184a8001a4484501a0006d42112680a07150000c9c424517a11e8a508e35a8469ab3cf4979c904a4cf224a6561232e5c8f942e46508b15e78d8ad4220559c8e2a400194e0014a5000a5180032849af13e000c9d00064d942c2649d112e4ff0969f0c134b6e08a18102d0728128600074001033087015000408a7fc8f000325908312084209627f88e21064689e91546840a600064f00056a8002a542e392600028f00050702e90340015ae000ad500054a8000a3c2db02a0ba40b0005040002a44 13 8191 6 63 11 2047 25 33554431
def cc_3_133 : Nat → List (Nat × Nat) := unpackCursorV4 0xb625b02c855c282b4102080e09700350da80d40680b401a00c826403009782bc05e02e046c23401808a084821050608300102002 0x4304d3a17e6847c703d2dd81ac2f44f140e258000a4c237022432517a18e8a4fb425685a92ac1b891a18c48afea23e86291e80064b61862550c212985f09442f049800324a0019245030909f18134b7408a2ee02d000414c2ec094001042002c6c7dc23042e5171f5a6d0002b6485c1ac3ed89b216a4b10a625000052e42c08f216c2510b335c00062842c09400056b90ae03400052e000ad7216a8bcfb545d85a1af000ad740056b865e3590015aac2b4d48cb86a30b234e8589a6c2bcd1615a684002a5d7ee92c800a95601c4a30ac2498559208006575e362b20019558550a8bc70525c922830a905d00042ca3941540010a296604d4710229f140f4b7206b0a725c84f12e000293000146909f36c8531b24294952148498fb523c12f11a42849700014a909e244 13 8191 6 63 11 2047 25 33554431
def cc_3_134 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40500a705302980490e48124092045122810c28409d94d846813011800b045801e38d086022430e1040c2000430200100080001 0x14a909e24486d0a443505104bc6b90d613886d12443589100032890d724a86b1231f240f4b7e06aa0a34c86a09c0ea00d1f668bd09f45d8709aec380d5400569a65e3490015a29970d061be4b50de25986d92b437494400549b0dc24a7e9124bf409221b648c002a4580c120bc74565c942a200194d86c8a543605261aa2910d3146000ca28006511c8e28296705d47182aa5901340010930d20450004209f200f4b7c06b0a725486689400029321606a8000a3486692e42d89521a06d90b536486792a4338931f664790cc128865892000a9121822510c001885992242fc4a2190088000a4c86209442c0d500014690bd13485b12a43109100032490c0034 13 8191 6 63 11 2047 25 33554431
def cc_3_135 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6ab41b40b02ae1ae0ae0ae07d97a17627607417407407026e14174002e92e02e01c91c01c01c01c01c006b041040002 0x2c6400162a4378db21586c90ff25c86792a3ecc8f1fba470fd22347da91843c49121e64890fc04480991a43f517a1f68a50df35e8731aec2e0d561446a4002b460015a2800a9580054ab0fa24e87c926c3e0915f5a4850a223d7d691d43948da1ee46afd023484709ca8444c4f9409a5c104517901ec1f00d4005468002a3600151ac3ccd721e26b90f00340015a0000b179f6e8ba002b5e0015ac800ad4a1ea6a30f43508791a743bcd080054bd0ee25d86d927428090800546c002a35846894a83c48400509a00284500141e800a0d400505a00282586e9b642acd921d84b90a52547db9263ed48f203047100e2347d9918000ad6a1d46acfb234e0015a6800a91800548a002a3687491ac0a88d21ce8d8002c5c7dc2284398da21ca6b0002b54868134427c981f684a90e41588718aa00031521424890d7148 12 4095 5 31 11 2047 25 33554431
def cc_3_136 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0dc1ab9a249099009008e17c97c07636e46e06836616606226206205c35825805805805805804e54a248134a01a000 0xa911f708bd11545d87e9ad43c8d5800569b12034a88f9a3000ad161ce4bb0c925a85912b42e495400549b0c924a88f123000a91400548900923e7d811ec2444a54282425c404d88e8228bd40b60fe04afb845c0015a63eb4d020c6488fb946c0015b64338d800054d8fb52680015323ecc9821c04b90af2547d792044555b1f5c6a10e53480015a241ac912232291118144001424445c110005689112244884822443c4e221a26800283888401a44488e22182691070340015a2443cd1220c08910d23488609a44140d000568852404488491c44208d220e26910603888281a0bd00b20fc04907b34887e12543c091a1902950ae14617a09d44084d8a4025cfaf12d84800ca84c045f728bd11545d87d9ad43bcd5800569b11434a8899a3000ad140056890c725a85692b444491a22048b04e23e7d711ec43852a21628d08f1295090909f2c136214095104046881822c4041105e605b07d025 12 4095 5 31 11 2047 25 33554431
def cc_3_137 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e009d819d809d809b058aa1654b640263815f885e825e015e005e005e005d81568e568056015600491a4881480148003b1a398338822a9c054b000a00000000 0x12e012000255227829913b14400049a02940500056bb13f35a0015ab000ad540054bc000a5a00052b000a948fa049d13e24a2ed12344f490800547c000a3a00051b000a8c800325a183129000c92c4e84852d40bc002852001426800a128bac08c00284523c822000a0f80050642f702e001416800a0681d002d18945f8c3a2dc61515e3028a6002b5f0015aec560d6e2a86b4002b578bd1ab000ad5400569f0eb34b0015a3c0b0d0c0054be002a5e00152ec5e493e2e449d16f24b84c92545b891e2c648d1592437dd92145608fe2ac47d15423d7b50afbc8856dd002aee4e1536e28a7b5fc52d97228ec671435cc09f800a4ec00526eae31338a989780064b62a225714b1298a50938006496284246a2b1214b882f800a16d1d20ae0028533e70279c3c1340050965d504723c022800a10c00507e00283b00141b800a0ce28205e2f602d00141580020a628004f139025001411800208430403e00281b07380b800a04e0986a900934c80991a44b51b22528c8002b4c7ee9a43f50d1000568113623800151a44cd1420a86d904645c2901a644cd5922588d912846482722e000ad320306910103440015a044c88e000546913113889809a000a0e225e068000b5400162f000b17625a6b312c35119a1a6bf50d2466668b01834100152e800a95400549a002a49001522800a904005472002a31000ca6c4ac52400328ae4d141001426800212400508a00084100141e800a0d40016b8002a3400162f000b1746686bafdd3591999aac040d4625269312834100152e800a9640054aa002a51001526800a9161d4474002a36000caebc805640032ab12715100142e80021640050aa00085100141e800a0d4003490002a440014a40006d713826a0f2125a73d92b37109397a4484002a3a00151b4494579e402b51241567268a926c853800329400194650b0a100064f8005274002936000c99000a4b800525a00284d001422800a0a400504200281d00040c800a05400102313745f89aa2dc4d115e25c8a6002b5f8951af000ad6c0056b4002b578931ab000ad4c0056a4002b4f84c1a7000ad340054be002a5b00152b800a94c0054970e824a001524800a91c00548c002a43001520800a8dc00546c002a357a10afbc7856dcf42aee4b1536e18a7b5f852d95c28ec6614300149f80064f400527712313900149b80064d4005266002931001497800a4ac00524e00292300142f800a16c0050ae002853001427800a134005096002847001422800a10c00507e00283d00141d80020e400506e00283500141980020c400505e00282b001413800a08c00503e00281b00140b800a04e22a8c10a43580015aa3ec0d021c24d90b126400152e3ed49600054a8fb3250 16 65535 7 127 11 2047 25 33554431
def cc_3_138 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d046822c51608914025f08f615fe2f8141e9654912291140881430a18108249e21190807863c01e00d8c6c03030e5039c04c001 0xfca24c8ae9223f0c9322b6488fd335c8b09aa40809b22be498fb323c8af094457049000505115a024001636000b1900056c8002a6c00051a000ad780056ba002b558ab9a93edcd2800568c002a5600152ac040939f6a49506e2467ee921000a8fa2ae47a00293957209880064b553c252001925530090800a13400508a00283d00141a800a0b4001052002825000410800ad580056aa002a5e00152ec28892a2aa48c002a3600151a80028d22a0252a5a12138882691fc1145f805b13f0255c69363da093154a479152138000c9a3d5c8f229224915034c8a911e28f88c000326800294c4da89c00064e22a06b514f3567b592f37e0949b04494cba2465cc91f29848c80052bc00195a000cab000a54a29c29cd8114a8a68a331a450954027c00193a000c9b29804c954a25ca3e12d38802691f811430805a0e90250c180e800206629802a00081152011e00064b22902411461448a48964510051494478a3f1288a309228cc8f146c25114412452d1a628f88e2290468ab516c8a38ae4514551c1829800193c00140c450c0500056d82fc34c00153625bc93000147800283817b81a000a9b227e498000a3c23e82a0bdc0b000504047a044 13 8191 5 31 11 2047 25 33554431
def cc_3_139 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f04f00ec2bf7b83b80b80b80b23b01ac279a7617416866045e15c15a15245205204e24a24814420dc0c0044040002 0x11681348b3922000a8d22fe26917e034001416800a0940058bd15745d0015af000ad4a30069317d34100152f45f09762f64b8002a4e001526c2808ea2cc46cf6c14d7410a2c53c4a54b024200284d001422800a0f400506a00282d001412c5c4961fa64a10692440005a245dc4d22ec0689b714c0005a21c501322f08bd1754520015af1978d686666ac002b5280c1a73f4cd361d8492fe024100151ec0388e400546afdd2316e40a6b2f051400327b174139000c9ab1a44c4fa409a5d90453e801e80020e62e606a0008318b112200028d22e26b909d3548511a643749b22e049901823c7ea12e42749222c248115523c0005a445a45122d02891672548b011c45b04d22d60691691248b4012000ad022ce4809f11440005a012040d00058bc65e45a199a2b000b14a2da6bd16a35284e9a73eccd362aa4b5166256001526bed492400548afea24185291cc0b48c400329ad81149000ca2c594505b8e27acbb1358b20268002124bb408a0008413e881e975c0d62c449916023c8ae892456c0922c0488000a34 12 4095 5 31 11 2047 25 33554431
def cc_3_140 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0056e26c435801ad07540ea805402a8014c0a9805183a30146028414e05901920024003b1a1fae2e205c00a821500280450008830e0602340400001 0x233e6b919b3400016b63ed55a0005ac90115608d09ae4680d42334680002a6c8cf13046608e00054691961388ca09a000a0e2324069191034801228466c942320068002b4c12f12043c48e23306b90423508cb1ae4100d423286b903d3508bf8a01478d0232228119235c81c1a84640d122fc2810f01388ce23641051823348a919936c8be92843bc92232e470002a348ca89c464c4d000507118f03477012d3a1c958005474002a36000caf29805695462ac0019528c68a7361052a31828cc6b142000c9f000a4e800526c001932001497000a4b400509a002845001414800a08400503a00081900140a80020440058be002c5e8ab22e800ad7c0056bd1bd35d8da1ae000ad6c0056b2002b570015aa800ad4c0056a51b23518d51a8469cd3e34469719d3478c71a1800a97c0054bc002a5d001527800a938005496002a49001521c5e8908005482002a3f00151dc3b48e800546e002a36001519800a57c0032ba00295b0014ac800a55c0032aa0029538c58a8bdb453de46296e861477278a1b7244fdb06276cbe137635099800a4bc005256002929001493800a48d5ca24200285f00142e800a16c0010b200285700142a800a14c0010a200284f001426800a12c00508e002845001421800a0fc00507a00283b00141b800a0d400506600282f001416800a0ac00504e002825001411800a07c005036002817001409c5c0d600056a8002a5c80c12c000a951f664a117824c8b69224600d9231048918626c8bf92a45dc5322d828917e2548bb0a645ac5122fa6c915f3480015a245d49722d44a8002a4c7d9924000a9120304811841488c18a2000a122304089169134 15 32767 7 127 11 2047 25 33554431
def cc_3_141 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8069a2a602980a30e8c09f127c09f027c075a9d014ca12c14909240490124049010c617b050314003860e003020c002c102240020000000 0x294432e22f3ed5169f688ac33445288f1af4698d6a3426ad19c3520015a3000ad1400549a002a49001522800a90400547a002a3900151a800a8c400329b1be149000ca2b610505b9827ad8713966009ab1bc4c400509a000849001422800210400507a00283900141a800a0c633e4791bc1288dd8923304d723726a8cb723800151a4670d3e3746970b434788f1a1800a93c005496002a47001521800a8fc005476002a37001519bdbc53de4a296e8f1477290a1c6e04fe36e2771b61378da899800a4bc005256002927001491800a13c005096002847001421800a0fc00507a00283b00141b800a0d400506600282f001415800a09c00504600281f00140d800a05c00502600294c8d422f469516a3408ad04145219a1af3f74d6a0226ac65c3520015a7000ad3400549b0f524a001524c3d092000548c002a45001520800a8f61ea474002a3900151b000a8d4005468002a316e58a6b61852597e28ac6e141000c9ec6cc4e400326ac6b131001426800a12400508a00284100141e80020e400506a0008318d211e36f08e0005468c4f15c8d68aa2f744f00052680028188d600a46a0d3e3626970043478209a1800a93c005496002a47001521800a8fc0054770f423a00151b800a8d8005466f6e14f7920a5ba3451dca22871b013f8d789dc6b84de35626600292f001495800a49c00524600284f001425800a11c00508600283f00141e800a0ec00506e002835001419800a0bc005056002827001411800a07c005036002817001409800ad021e6490002a348d4a364478db23506c0002a4c85012043c88e00016891a42488d21a846991b234a8c0fb436c0015b4000ad91fba6c11802508d191c000a8d00016b919f250 14 16383 6 63 11 2047 25 33554431
def cc_3_142 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00dde07b80f700ec05a46b4806881d0039616d4b5982b301581eb005502a40d48028c0d1018639001a0003f817a0ae819b43b6806d00d60944d0051 0x21446b0002b5487c1a4404097218c4911d72408599a60002d4000168048b03419a22f000b1680058ac65c4528ee9ad4770d5a18c69cfb534d001526becc92400548b01f24186791cc0bc8c400329ad8a149000ca2c76c505b16272c741318ed0268002124bc408a0008413eb81e97800d63b0498000a348079ae475cd51fd04c91d624c7da91e000ad762ae6b4002b560015aa800a9780054bafd424e7d992541a491a030484002a3e8ab91e80064b5480252001925552890800a13400508a00282d000414800a0940010431d0128000c922e149923a64b91d225474a12629808f239e2700019348e812647204915d44811cf23c54e918000a5214b42800019345038a000064e1db64b4e922566e712731cc90973647caa6232000caf000a5680052ac0019528e68a7362852a39828cc7214252189f00064e800326caa51325300972a744b4e2c09a4890450c381683b009430c03a0008198e580a8002044005690ae834054f11e2ba45000032591c71208e40962a748e238e468a741647778a600064f00056c8002a6447612600028f00050702fe03417e1a6000ad100054c8000a3c1820260bf80b000504000095c00049a000ad740056aa000a5e00152d000a9580014a47d524e8e1925178891a384484002a3e00051d00028d800546400192d0c3094800649638224200285a47582b000a13400508a00283e0014190bf80b800505b1f745f8fb22dc7d515e3e28a6002b5f8f61af000ad740056ae002b558ac1a9c550d4800569f0fe34b87b1a5000ad1e0b468d02e34300152b800a9580054ab1eb24f8f2927477c92e1744951de2478ec923475490e01448515823f8ea11f45508f5ee02bef2615b7488abb94c54db9a29ed8814b6628a3b1c050d73427e00293b5ac89c800a4dd5d6266ae71318e889780064b639c2571ca1298e4893800649638c246a9b1214b902f800a16d1d40ae0028533e98279c541340050965df047244022800a10c00507e30303d00141d800a0dc4aa06a0028338e28178bf40b40050560008298e2013c7000940050460008210c280f800a06c1d602e002813 15 32767 7 127 11 2047 25 33554431
def cc_3_143 : Nat → List (Nat × Nat) := unpackCursorV4 0xf301e603cc07901eb0f7eb1ba8b4066010b0216002c00550696292c025804b008e10d4917862e025a04b4016802b04187c281048109000e081c00007 0x47f09123fe6a91fe24c000d2247f44a00052480018288fd8120006d3c003696001b47000da1c80893e4024972002478fd12180068fc003476001a37000d19800a53c0052960029470014a180064fc003276001937000c99800a4bc005256002927001491800613c00309a00184b000c23800611400308600183f000c1d80060dc00306600182f000c1680060ac00304e001825000c11800607c003036001817000c09800b17e3a88bc002c5d9169afc8b0d6e4566af2223530015a7800ad3400569721d3490015a3c860d14005686002b4100152dc7b09680054b2002a5700152b000a94c0054a2002a47001523000a91400547e002a3b00151b800a8cdee22bef2715b74b8abb95454c00529e00194d0014a5800a52a42a2932031480014a3800a51800328b1f91440014a1800a505ba027ed8d13b66389bb1d84cc00525e00292b001493800a48c0050be00285d00142d800a15c0050aa002853001427800a134005096000849001423800a11400508600084100141f800a0f400507600283700141a800a0cc00505e00282b001413800a08c00503e00281b00140b800a04c0056b90a235087e9a446649521924910162408eb1a4000ad123d44b91dd2540015263ed4920005488fdd2400015b6478cd800054d8fb52680015323f749823d24991dc24487e124432052202a2810fb35887b9a4000ad1218e4b10142508d492247d05223e62880028488f9022000a91800548a00283d00141ac55d1780058ba002b4d8f81a2800a9580054aa002a468f7922c5ec9100052951ee1498f68a4000a51800528200284d001422800a0f400506b0f935887b9a4000ad123c84b100f2508371220002d120006b8000b4438c82647a916a3d28ac33435e0015ad000ad58cb86a4fdd34e8079a6c3e892a1fe49305b24680d120800a8f63d0474fd22397e811c416c8d800546b0182316c60a4b1d450400327b1e7139000c9ab1c84c4fb009a5e10453ea81e80020e63cc06a0008318ec12247884a00014691e224c8621224790d7218c6a90ac2648f19263f748f23c22511e0124 15 32767 7 127 11 2047 25 33554431
def cc_3_144 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0211883060c0810a04067699816504fe63f00f423d00f403d00f403d00dc63700dc03700c853200c023000c002e080ac02000800104001 0x910a2f487d149fac6bc65e35a1999ab4060d4800569c002b4d001526800a91400547a002a3900151a800a8c400327b21e139000c9ab1e04c400509a00284500141e80020e400506a0008310005ae000a8d243606865e45d7d9a2c8ccd155f6c8a2002b5e0015aec870d3a434684002a5d00152c800a9540054a31f024a001523000a8f400546a00195d6c78ac80065564322a200285d00042c800a1540010a200283d00141a800a4e00052811ee35a0015ab3dc89795b64b4e982567001293744939b20494cc824663c921000a8f8005474002a36001519294c5780032b40019565528a9485c539b1e29521614663c0a100064f8005274002936000c99000a4b800525a00284d001422800a0b4005052002825001410800a074001032002815000408c85092000548921023800151a28284e241e26800283890701a4830532416288e0113c00140c4828051a162780029349028ae305455242669f21234b9089a3c834d0c00549e002a4b8f6925000a91c00548c002a4300151f800a8ec00546e002a335570a7ab6c52dd3028f20914390409fc81c4ee40c26f204133001497800a4ac00524e002923001427800a12c00508e00284300141f800a0f400507600283700141a800a0cc00505e00282b001413800a08c00503e00281b00140b800a04e3fe4811fc024 14 16383 6 63 11 2047 25 33554431
def cc_3_145 : Nat → List (Nat × Nat) := unpackCursorV4 0xb801641ac805900ac0d5802b005306a6014c028035000a0013616347195b30044c288c18f841d0436086c00c8219002e085808885021e04000800002 0x12f11c000a8d247e27000193400041c48f80d04bc470002a3491e09c00064d000107123b03491c91c000a8d018027000193400041c48e00d246c470002a3406009c00064d000107123503491991c000a8d246427000193401201a4910d20005689242248000d22000252248028833706c44502e0c8813247a07923a03491b81648d00924620393d245f9e6a2ecf2d16e77a8b53df4579eba2b4f4d1567a46bf3cf35e9e69aecf2cd3e78c69d3bd34d91112fc7c496e31c4af181253897127c45892e20049305e247823921c0c090677047e002a3d9d911dcea88ea74c47338e2389c691bce108d800546b37f2349ba119beec8c5efa2bef2815b7508abb95854dbb629eda714b6c88a4b33051d922286c7a1419b509f80064f66c427734d13a9a489cccc44e265c26f312136000c9acc2c4d25ee266be31315ce097ad6c4ad63224eaec1234c482fa4ac16d1e60ae893053420027a0a0134d420966050472f30228cfc10e5cc07e7d903d97001dcb180e80010732c203895e81bca080da4ee06b24603491801980020c460a05e2c002b13e81387d808c31003e13101b07700b819004e14248921414800162e3ecd161fac8a8002c509109ac4870d5245c490002a449098ac480855230c6a92121589008aa46211b24546a12111489000a247fc5124480692101488fe8a22828522450289226248000d2247f00d24486a922034890d9a248381223f608922a46490fa2c48691500056b90183587db1aa000ad42452470002a349068ac47e855244e27122513400141c488c0d0001689220034 15 32767 7 127 11 2047 25 33554431
def cc_3_146 : Nat → List (Nat × Nat) := unpackCursorV4 0xba15d02e81740ba0571ab815c0ae0570288d4019c14c0a6013009804c0230d1808c04602301006218100058a2c00c2860000c000 0x17a14881994013db5892eb50136b4892e34092d83c92d03092c15c0ea15492b94c0d414492b01892a81408c344929a4c07f2440b584863e84006f358928350068348927b4092713c92693092585c02105492504c00a84492482c92402493b34f93ab4b93934a938b47936346933b4393324f49624b29ca47324243932a3f930a3d35123b29c2371e523548123391194f8f914b8c79478c114389793f88b93b88093982f93782413381893192f92f92f12b92c92792a1237bf04f79484b75104772b8436ee03f6d403b6c903966683764903363d83192902f92882b9260279238235ce81f5ae01b58d01757681344604c92283491c82c91b02491981c44584c91f83c91e03492182491901c44284c92083c91f02c91d82491c01c91a814 13 8191 6 63 10 1023 24 16777215
def cc_3_147 : Nat → List (Nat × Nat) := unpackCursorV4 0xde2ef03607b00ce2e70310acef640b105880c4052428054009c14a12308a9c5402a01500a803c61c08c086003001800324102002 0x9401ae1880d024fe0b83c20544968241c8915000168927d04400052a00029124f625000192412e012000255000128927913c00149a02fc0525028b527e4562a09af0002d680016ac6863521929a749f0d34001694000b461ea1a28002d1066468510324981a120800a8f4610472002a3593d118b6505258fc28200193d0c509c80064d64f026297405e49602d14e41591280a47f204e3908269c70130d440945380461ea0228f281106800847da03e19101e8c180b858405427e0260fc01106240782660340ef01603300914a8d124e08a852a3469381a28da88f46d646b27413980a898c9cc0e588206327034818c1a24644910a3c288ea414428a82249c0d38a5869b26f24d1e1122a4b48e4c244630c81499370a0c8904f632026ad41049936820bdfc0f5d4606a52c24c00051e49ac4a24d424926902893401225d4d10fe66a831524438f9a34990d14e3a6883152361b591ac98c4e606626326203963e8188a9cd124c049828d244 13 8191 6 63 11 2047 25 33554431
def cc_3_148 : Nat → List (Nat × Nat) := unpackCursorV4 0xb435a02d01680aa2d502a814059824c026012c1940c2221010807833811c00e007003801b82d815852c01600986091010c080001 0x8118ae45d853000527926b12c95000c4a7c051ef649929d23c94e0944a6c4924d004929524c91911e4a644a25302492680246cc0a43208500a36090c410403ff1a2307011252a69529434694991e97a48d620c2730371316cc01cca480c65182b928b14c93489e00064b252003128f01428d9a43200d01b2e090c8104060d9221ff4d1251869b28b34a9451a34a24d15b2e47328823194389e97a04d620a07303603162902e38c013000307928502c94201249a407256e8bb2b645a95da2b4ae515657069a5e734593b12f4adc9764ea49d2b624d9391264ad48fa46247a000a3c8820a4c0d450656225b2b012a957894caa84a255224d2a81259508924a78485b2a092c7f04194d016ca5c0aa52c0532910289470134a3409650c0492830210005a20da81324fa088318344 13 8191 6 63 11 2047 25 33554431
def cc_3_149 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa723640435860fd1cb36362ab8d702e05c0a5522a04400800f89e12d0418620c0180300600b114202800000 0xd2220a8130bd008881845c31aa2a4a04d700016992c123896011a4afc4e257c26882905c2f382a1f680f256a07124003095e12e4ab44a254a2492940289450124ae89724e04992a41249448121ff115105c4892ac1289510924a4c0a250e0480242549538924a300900484892ae1289530924a540a2516048000b444170260dac1124404992b423c9350924acc0a25640492ae24c91991e49a849253205129002488492440e8900a482910151404001a23fc851255c6952ad34695611e97ac8d62122732ab1316cd01cb2100c654e2b92a614c93589e000a4b253003128f0142921a440e0d022102910391407f89221ffcd1254e69b2a634a9529a34a90d162104732a323195109e97a84d5b32072c83031 11 2047 4 15 11 2047 25 33554431
def cc_3_150 : Nat → List (Nat × Nat) := unpackCursorV4 0xf417a03c83e01ec17213901c02d826c03409a00d006413201882c406202f09780b425a02d01506670b301980cc0135060c186003 0x96f9ae14a80d25ba6b8000b540005a214b00d00054692d313896709a49ac0d259207a5ef03591991e4b484a259a24926a02491991e4b544a00032492b402496991c4b488d000326926903496401e97b80d64644792ce12896689249a00925962780029349190964a740510028a92c923800151a4b204e000326882e03496da2ecb6916a5bc8ad2dc4559629af4b6cd7658869d2da34d885124c0ec90400547b2d923a96c11ccb5c8e25ac46c002a3500151a4b508c5b36292c85141000c9ecb444ea5a02732cf13896609b00064d40032692ca13196382697b41164ce06d2b503529b81a4b14d3e5886972c33479189a1800a93c005496002a47001521800a8fc005476002a37001519800653c003296001947000ca180064fc003276001937000c9980064bc003256001927000c91800213c00109600084700042180020fc00107a00083b00041b80020d400106600082f000415800209c00104600081f00040d800205c0010265ad34441682617ac11000548882c04c2f502215b8d110560985e9044 13 8191 6 63 11 2047 25 33554431
def cc_3_151 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0ba0313620c41882e34ee949192033a6740e81b23606c0c919032058cb01602662fe50c8991022031406000 0x130023897f91a00064d246407126903497e91c000a8d17dc27000193400041c00900d25f64712fa2345f409c4be44d00010700240349849a44c1cd117e24913052446288b638bc57000329930313c98089a4bf84b259409128304497e00c4be00500054692ec13897489a49ac0d248a4792eb12897409249a80904bc470002a3497909c4bbc4d25c60707de03412f11e000a8d25e22512ee1240014141f740925e44712f1234000c9a49a40d24864792ef12897709249a00925d84712eb23406009c00064d25c40707dc03406011e00068d25d22512e8124000c141f6c090fe08b882236c4c19ae0002d325ec4912f524497a11c4bcc8d25e02912ed14497509c4b9c4d25c20907da04493381a17bc51107a0985ad0442f70a220e0130adc0892e323800151a4b884e00032692410349729a4000ad125c8490001a444178ae17b45525c22992b51440004a020f8170c6a0a853f044 11 2047 4 15 11 2047 25 33554431
def cc_3_152 : Nat → List (Nat × Nat) := unpackCursorV4 0x8219fc37f01fc07f01fc07e05f417329cc07301b464c853004c013004c0130047146ec1b005c4170044611003050c0018606000060000000 0x98e0ae4c6c53261c2792ff12c96680c4a3c05207a68110d14881f0a03fd491184228931c34d98d9a54c68d1a63268b10d23998c118b6844e662e26283103d2f881ac0905722ee29931513c987096000606262802932845d993a2d4cb115a6548aada03499949a0cc4497a6504bb31024e993926cc988fa5fc47abf023c8858a4c0f050664625b32212a990894cc7c4a263c24d31d12598b0924c4c48506009a5f0045976816cb300a80030520018289470134af809650c04800182106011e4c384a261a2480018289340124c44d3e62069730f3479861a1800693c003496001a47000d2180068fc003476001a39000d1b80068cc00346322514f8f98a5c64c51e30628713013f88c09dc1804de09226600192f000c95800649c00324600184f000c25800611c00308600183f000c1e80060ec00306e001835000c1980060bc003056001827000c11800607c003036001817000c09cc284d26002592fd01897d80a314c571c6229930813c97f896000a0625f402930613c9820964c084900030312f901412f11c000a8d17e627130413496581c4a140d04bc470002a345f909c4c084d0005071284034 14 16383 6 63 11 2047 25 33554431
def cc_3_153 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc06507281940c616303181842c206103081840b6331a9784b034062000e8674034194188863831810c006002040820400200004 0x267c46933b04c07f8224ce48e267046133605c02582a4cd413003c08933403c99981a4d20d3e68e69734634797f1a1c89c93e3e84971952478c2121c4c48fe232477061237825119b53853dae4296ea61479a28a1bc144fdabc276cce1379a2099cd0c4be68025733f12799e891a62813d25c0968f404744a821a1040fd06607a6a303b30301b97cc0d468206630702f16181589fc09c3f204733c01f99d00dccdc05e664026c893406d10a43220901b42290c8b1405e222c32191417e869933023899791a36805619142a000193c99309c4c144c000307128d03499692e4c6849251404932b25c98c8924a240918406a8c8724c9900944c5c490003051288024000d2a4c70492518048001a4498d8924a2c09190e68000194899291e4c3449000305132402498011e4c3449259c0512900246d111ccc808c506407a5f2035 13 8191 6 63 11 2047 25 33554431
def cc_3_154 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ed07585ac0d6067131898c0c215d12d856c0ae25702b814c4a01af85702b8056187903801c00e006042821400a00500088001 0x4d7cd701806a80c034494a81a4bfc8d262a26935b0389ad01a4bfc8d261c2692d303894c81a20dc0f4bee06b30023c9868924b480a2530049040340887924443c8e66a646283603d2fb01acc008f264a2493510289a8012308855190e2892920449aea2ecd7116a6c08ad35e4559a41af4d74d7668e69d35c34d887124c0fc9066b247b35823a9ab91ccd588e26aa46d3542359a911a4d3c8c5b4629334e14198609b4c984d400326883504d2fa822cbc00f65a20752e403996781c4a5c0da57e06b291034921018a6d44a000527134b13001a8903e00979ae44b4ea62567091293774939abc494cce2466019212e788f96bc474b1b2365781192f085780032b40019565df8a930f05380032940019466010a14d304f800527400293657789931104b97e225a83404d2fa022862c0b42680520f0025033810862807400103334a015000408b84c5118082a934215c5a20aa4d0453165c28933e120 13 8191 6 63 11 2047 25 33554431
def cc_3_155 : Nat → List (Nat × Nat) := unpackCursorV4 0xe21b173ae70c2d842db556aa13da0f3d4728cd96b2d04ec9c13821627c4c0981302604c0980e505808001000 0x9bf23c9bd9289bc9240014289bb0240016349801389871349198389358347e7a389bda34060138000d3496a8389500347e4a389bca34060138000d34000c3894f8347e3a380016349a8938000d340004380120347e12389bb2340005380121349a803898a0347e8b489beb4481126c8baa5c00164c9be23c9a79489899449bd1289bc12496a04894f0449bb8289ba8249842349871349b78389b683498523c9869240014289b602412f2380016349b3938000d34000c3894e03412f23c0016349b3128000d24000c2894d8249b7a380016349b2938000d340004380120340006380122349b69389b61349b2038000c346ecb6c7bd35c62234c9b9a489b92449b8a389b82349b1948000d44986134000c4894d0449b70389b58349b3a389b32349831349b28389b20349b4b489b43446d1a586462509b1a4c9932445f8a405e2158620150000d4496804894b0449b0b5c94a034 11 2047 4 15 10 1023 24 16777215
def cc_3_156 : Nat → List (Nat × Nat) := unpackCursorV4 0xa812a00a7069c0a606980a602902a402900a20a880a202880a20270672a998c66018c363018035a195c3540d4823184c403100c402c1402c 0x9d012e2e2095273e498b722449cd8904e6c8d273009828f0449cb09e4e544c27260b81de0549c902606c81127220593900249d29a7ce90d2e74668f37c34386e127c3dc92e32e48f3a22438f411fc3948ee0c446f3a12337c18a7bcac52dd5428ee591436ef89fb6a84ed9a026ec941339cf097ce744ae73824f39a1234c5827a4bc12d1ea08e89704342101fa0e80f4d480766070372fc81a8d080ce73205f39702b9ca013ce3c08c31803e13501b07900b81a004df708b10414507e91a6444c9620864a0002a3c9c291c4df48c26a827131d13400141c4aa00d27184b931a1249528124e289726322492a40247fb9aa41089326a62513181240014144a8c0900054a931c124953812000a9126362492a60248211a0000a92270e8bb38645a9c5a2b4e251562266933883419c192f4e1c97670449d38624d9c291f4df08f5fa0478da41496468a0cdc84b66aa2553681299a90944c7849a65e24b316124983890a0e4134bf008b2f502d96b015000a0a40050512a9026960012ca8409000504225e23c97f8944c3449000505126a0249c19a7ce08d2e70268f380343001527800a92c00548e002a4300151f800a8ec005472002a37001519800a8c5f0229ef2a14b7540a3b96050dbbc27eda913b66789bb24c4cc00525e00292b001493800a48c00509e00284b001423800a10c00507e00283d00141d800a0dc00506a002833001417800a0ac00504e00282300140f800a06c00502e002813 14 16383 6 63 11 2047 25 33554431
def cc_3_157 : Nat → List (Nat × Nat) := unpackCursorV4 0xa10a2d68519fc67919cc66539940650194065018055431500520948051054014e092c32a84a4129009830290080020008001040010000000 0x2d124fa0693c54569e222acf08d7a7826ba65e34632e1a28002d127804930142419d611d4e188da77e292c401419ae09d4c9c4d903009b3be0453f801ecb680ea56c06d28103593901a4edc8e00054680c0138000c9a000a0e25660680c0238000d1a4ed84e000526800183895901a4ed48e000546935b138000c9a00020e0048068000a3801211a4ed04e000526935a03899201a44b0db243e6b901834c9d9924000a9127004693591489918a24ef04e27762680028489588224ee80e277206937e2349db89c4ed84d276a0713b403488a1ac4110d427666993853447e89a03ee09620284a0002a449ab8a44c845125b00912af0449d89ae4ab40d275e6b825e35412f1a24ab80d1ff04a90422449558224eb51767588b53b04569d722ace94d7a75a6bb3a434e9d61a6c4509267564833802369c291a800a8d1b4a292c8e1419b989ecd604ea6d227335613899109b4cc04d663e26930913141e02697ec1165ec07b2d903a97281ccb5c0e256006d2c103595501a49100c536c2781c8230000c964ea04824526bd0f735a8cb9ab457cd4a26469d0e534a8311a33f78d09f6c4bc002a5a00152b3ecc94a02049c002a4a0015233f7490a03047cfd123d5d009ead7c4e563826aaf1131000c96cea44a400324aaef12141d82697e811461207a2c403914081a87ec0c461005a0008299d381280020862c0488fdf254 14 16383 6 63 11 2047 25 33554431
def cc_3_158 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0521a9014429f1ce0e646fbc7d03b99dc0c935a52c856027da3e015cca8240a2000f8478238206b02080c20600208100042001 0x276247138c2349b089c4cb44d25be0712bc034940026cf701163366a90022549370223ab895185c2a926d04419222a4a00d724fe0693c445e9e3a2ecf78d7a7ba6bb3db35c9e81a74f38d3618e4b33da251915126c66891676047538b2366a00accf64545f0a29aead1459b009d4cb04da7b00ba600055498024a264104fdc07b2de03a95d81b49f80d64d80693af2389c511a4d7c4e26562692dd03895d01a4f3917a7a28bb3d635e9ea9aecf50d7279069d3c434d899926c19091675c4753892366f00a6b3485166bc27532a1363528248d0c1065b80752b90369e0a344f3919278a8a93c234c9d291c4e0c8d269027131113496281c49d80d00016a8000b5c32e22f4f451767846b53c93599e81ab4f44d467a068c333345001526c07c92400548afb32417dc91cc0248c400329ac4a149000ca2aefc50578a272c351312a08268002124d1208a00084119601e97fc0d679c8ad3cc45519a1ab1970d540016a93c934e9e09a6c45492608a4833ad23a9c391b369852591e28335d13a99409b20fc134bfc08b2db03a95b81b4f28d72782ad93c45649e62324f24db27484713822349a389c4c404d25880712750349e51aa0002d7000168852c0349e122f4f251767908ab3c74521999ab4f20d54cb869d3c734d00151ec0388e400546afdd231000c9eb0e44e400326ac02131195826982011464a07a0008392aa01a80020c67866b852a03493801a4f0cd124e8089273044 13 8191 5 31 11 2047 25 33554431
def cc_3_159 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd1190172006302c2098403040e080be07407a643cb039601280a500480490011811b8f3602670ace01980b3006502b6296c02d01540c132c2400009 0xd4246ca0113634d49800032c8d2815477d0a250044f27fe268bc156c66b2363ad0db00032b93fb1507591ae4ff05727f28d8d352689fd93200065b140e2500029389fb89800a04827f28bd3d945277f12d3ac4959a88494cd42465b111d2c7c8d80032bcc0215a61e8ab000654800329cbbf14a66b8a3000650a7f027c00293a00149b2bcc4c978225cd3512d422026983411427005206c0210c700e80020667ec02a0008110006b64fc4db0c426b832a3509f583419a8190c18068000b5c25f9a64fc80d00016b93f203400052e00029327e02500019240004ae00025327dc278002934192a2e80031646468aa000c519f99af1504d740016b268d3553591a90002d440016a13f134e9ec1a1000a9767de4b2002a5518592880065767da2b20019550c70a899a8158a800aa93204a47c0231ac80f4d4e07462603626d01a93600d27c80a891a0349f58b60002580a800c869405448f02218f8d70c7a6b8000d6c31423623e8db0c786b93e926c9f41304f9c5b27cc2c066a05c9f18284f901700012d13e31643058a219a41b0654098622044a0aa2fd04d17a78c8bb41835fa0b1af4f3cd7683069f41634ea0a9a5d04cd267be6873d73429e99a0d04897c0054bb40d25b85d12cd03095c0054ab409253a02128c8ac93e3ea49719d2478c2921c4d08fe234477065237825919d00c57c0032bb3fe15b6998accff455c0032ab3fa1539fa8a8be1853de58296eb014772d0a1b7844fdb56276cd313764a899ae844bd6c0256b1e127579091cfd017e7d80bb3ea05b00042ccf9415ccd00ab3e2053000428a63013d2620968f704744d021a1240fd08607a6a603b31281b98280d468a06630a02f1628158a0c09c3f804618d01f09b00d83d005c0d40273ce45c9e222c4f80db27464713812349a309c4c3c4d2586071271034 15 32767 7 127 11 2047 25 33554431
def cc_3_160 : Nat → List (Nat × Nat) := unpackCursorV4 0xd805747ae805c02b20ccf2d8c23082521e9c11380228942068008fc09f803d046a20c0298002e045410a80148129004c0c20f0283030404040800002 0x12b8000944a10a2f4ef91480016bc66335a2a01ab0002d4864469d42034d0005a50002d187d468a000b4419b1a1000a8f461a472002a35a0f91880064f4320272001935a0f098a4d01691f80ac81b04e3a80269d381307d408a34804240a01f0c940f524409941c03c3150aa000252283628833106449302e0c9413288c8bf44245ea1fa2ed05515e8268ab3cb4539dea295054d5e87c6ad4133559e59a7d0f4d3a77a69b22c25f8fb12dc68895e30e4a713524f88d925c1a891e09a48743c23f00151ed0e88ee86c47343523700151ad0c88ce014462f8715f7968adbad455dcb82a6de214f6d60a5b36051d92e28743113f000c9ed0bc4ee85627342a137000c9ad09c4cd86c262ba412f5b1895ac8849d5ec24698d05f49982da3ec15d1380a685004f4250269aa012cc6808e6290451a3821d0980fd02607b42403b00041cd08c0de83a06b41a0330004188c300bc5900562850270ff811863c07c2720360f6017036809cf255b27988b94143589e71a80002d727e40b941445e9e122e8cccd786686ba000b5c9e29a74f38d361924b34082516a10accfe45467e20ba63c05531081ed05c0d67848d941445c9e22284f14d328288bd3c945d1999af1978d740016b93cc34e9e21a6a120134c4608afea56ca08934000a9928164a940f1248609ae503c97217a4a10c946ca089b64314d800054c90af2548ee12250404a281c248fb556c8342364684db00054b940a2508cf9ae502c9728108d90c5368a051b2000a9b14102781ba230000c9650184828108bd3da4528f19ad4678d5a19c69506634600152f3f7496a0224ac002a520015273ecc92a0d248c002a427da91f43148f574627ab20135000c96d01c4a400324aaf3121422826983c11458e0721fe03118581680020a680a04a000821608ab650085a00032c93fc154a0009234ecd728002b8d36150 15 32767 7 127 11 2047 25 33554431
def cc_3_161 : Nat → List (Nat × Nat) := unpackCursorV4 0xa259f267715d427111c407101c0156694c353014814c191c545090444101040400499a230c8c02204706151c4c20d1818706001020208002 0x9e422f19791767a06bc33435d9e81a74f20d2678a6853cc34100152ebed49640054aafea251000caeaf045640032aac1115133482e8002164a800aa00085119501e98c40d67a28bb3c745a9e2a2b4f311546686bd3d135d32f1a74f1cd35f7049304e24100151ecdf08e9fa4472fd02389c011b000a8d40054690182315e20a4b26050400327b2fe13a5fa09cafc04e261826c001935000c9a31104c464e09a63504519101ec8c40e800107200083893381b14fc0d4a6e0680008318949b24694d71fba69943b2480015224690d328684693c045ca1d9a64034d000054884f7044a1ca2f4f0114a3ac6b51a335689b1a74064d080054bcfb525a7da12b000a949fa849c002a4a0015234060909fba47d00d23d000c96d0e04a400324aaf812142702698b811461a05a000829a1b812800208601c698002a3ca1991850d08f20288b900d348a199a240049923d44b8002a4c6eb1b23ae0d71804699430148000ca23adcd328522693bf45ca1812630e09000032884f5044a1722f4efd149de44b4eb62566f192731149080032bcbc115a5e00ab00065497f829c00194a000ca3311050a85a27c00293a00149b2be04c980425cc3812d42682698b411432003a000819a1600a800204587269800193ca1409850a44f18808b8c38248a1412230b4591e142b800194c40c22e2030d911fa6b8000b4c31602a5094121028088315044a0e01a213057284a29800094042782e1820150aa80887f045c30422a4ef8d7000169884b05c40a01e506c0c27b86894220440005a249f40d00014b8000a44 14 16383 6 63 11 2047 25 33554431
def cc_3_162 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb017e72e435c80b8036616b435601a60d3e1e7c04f809b09320a5c13aa27500e609cc039807300e601a848dcf180630006000b02071e0e001c00007 0x3e24979c504a4d1b24a66d9232e9c8f95f8464bfe15e000cad00065598882a400194e5e08a5337051800328545f13e00149d000a4d95f6264bbf12e689096a148134c7408a19302d07c812864807400103345e015000408b129171b5e6b8c35350000ca65168501b6027145b14c68912c5168951ab82d800195c7128a219151b00018b86213544bf1a2515c160d140a944e044a2b8ae0002540c7228868905419602618fc1100018b832c35831e1aa505cd10d1409944d04031c01a0002d728a84a14531509f902e00029500014980009540004a60c891780018b4000c56193229510cd6a82e6ac67b34d3581a50002d240016914523462a01a28002d0400549a30f249001522d14490623a473050231000ca6864852400328b4501416d709cb2684c53100bc89f0523450271504134d6007a6aa03a32201b13f80d49fa06944e04c43e01a000256289a2a869906c2a082e220811289807944b034a2501651240927a48bf43d45e9e6a2ed118d6e8846b543f359a0c1abd058d5a7a46a73cd351a0c1a3d058d1a87c68b22d25f8fb92dc69c95e3124a747024f001526d1b492e8d4493469247001522d19890e13248313723f89091dc4708e60d846f053233827918be2057de5c2b6eba15772f0a9d18c53c00329b46014ba2e8a4d17051c00328b4591436880a0b7904fdb64276dad13966d09bb2744cd932262ba612f5b2895ac9049d5f224698e05f49a82da3fc15d13c0a745804f344026d15812c001093455047a27822d12010c00108285603f42881e9aa40ecc8606e6370351a50198c380bc594056287027100811864407c2760360f8017037809d0511927828c13e03549ee1a250880d278e8bd3c145d9e81ab5050d5688a68d4443459ed9a250e48e602c46342e13962109898cc13688608a81903da1081ad05115a7908ab441356a201aacf50d527a269d3c134d 15 32767 7 127 11 2047 25 33554431
def cc_3_163 : Nat → List (Nat × Nat) := unpackCursorV4 0x9029008278207e27267207203bc2e62e02c12251e21e01071000c2006000 0x28de490002a44837a363ecd17243868946e25800152a51c85228e2289468244a378a451b8d721386a112034800152a432492201248122e35e8b81a94290d2a0da68cfd625e00152d000a95a0304a4002a4e7da92541b8918005484fb323e84e11ead9c4e55fa26200192da3609480064955f624285304d31d8228c400f451006a30f02d000414d1ac09400104301f45c88f1ae4024d4000549946724088f91c51a09321386b1467354870936000a9722da489462148000ca233751b177e8b8f77344a3292451909128c22b0001954a31124516c5128c24b8d122506d89240006551a84290c35140 12 4095 5 31 11 2047 25 33554431
def cur_3 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_3_163 (Nat.sub p 5216)) (cc_3_162 (Nat.sub p 5184)) (Nat.blt p 5216)) (cc_3_161 (Nat.sub p 5152)) (Nat.blt p 5184)) (cc_3_160 (Nat.sub p 5120)) (Nat.blt p 5152)) (cc_3_159 (Nat.sub p 5088)) (Nat.blt p 5120)) (cc_3_158 (Nat.sub p 5056)) (Nat.blt p 5088)) (cc_3_157 (Nat.sub p 5024)) (Nat.blt p 5056)) (cc_3_156 (Nat.sub p 4992)) (Nat.blt p 5024)) (cc_3_155 (Nat.sub p 4960)) (Nat.blt p 4992)) (cc_3_154 (Nat.sub p 4928)) (Nat.blt p 4960)) (cc_3_153 (Nat.sub p 4896)) (Nat.blt p 4928)) (cc_3_152 (Nat.sub p 4864)) (Nat.blt p 4896)) (cc_3_151 (Nat.sub p 4832)) (Nat.blt p 4864)) (cc_3_150 (Nat.sub p 4800)) (Nat.blt p 4832)) (cc_3_149 (Nat.sub p 4768)) (Nat.blt p 4800)) (cc_3_148 (Nat.sub p 4736)) (Nat.blt p 4768)) (cc_3_147 (Nat.sub p 4704)) (Nat.blt p 4736)) (cc_3_146 (Nat.sub p 4672)) (Nat.blt p 4704)) (cc_3_145 (Nat.sub p 4640)) (Nat.blt p 4672)) (cc_3_144 (Nat.sub p 4608)) (Nat.blt p 4640)) (cc_3_143 (Nat.sub p 4576)) (Nat.blt p 4608)) (cc_3_142 (Nat.sub p 4544)) (Nat.blt p 4576)) (cc_3_141 (Nat.sub p 4512)) (Nat.blt p 4544)) (cc_3_140 (Nat.sub p 4480)) (Nat.blt p 4512)) (cc_3_139 (Nat.sub p 4448)) (Nat.blt p 4480)) (cc_3_138 (Nat.sub p 4416)) (Nat.blt p 4448)) (cc_3_137 (Nat.sub p 4384)) (Nat.blt p 4416)) (cc_3_136 (Nat.sub p 4352)) (Nat.blt p 4384)) (cc_3_135 (Nat.sub p 4320)) (Nat.blt p 4352)) (cc_3_134 (Nat.sub p 4288)) (Nat.blt p 4320)) (cc_3_133 (Nat.sub p 4256)) (Nat.blt p 4288)) (cc_3_132 (Nat.sub p 4224)) (Nat.blt p 4256)) (cc_3_131 (Nat.sub p 4192)) (Nat.blt p 4224)) (cc_3_130 (Nat.sub p 4160)) (Nat.blt p 4192)) (cc_3_129 (Nat.sub p 4128)) (Nat.blt p 4160)) (cc_3_128 (Nat.sub p 4096)) (Nat.blt p 4128)) (cc_3_127 (Nat.sub p 4064)) (Nat.blt p 4096)) (cc_3_126 (Nat.sub p 4032)) (Nat.blt p 4064)) (cc_3_125 (Nat.sub p 4000)) (Nat.blt p 4032)) (cc_3_124 (Nat.sub p 3968)) (Nat.blt p 4000)) (cc_3_123 (Nat.sub p 3936)) (Nat.blt p 3968)) (cc_3_122 (Nat.sub p 3904)) (Nat.blt p 3936)) (cc_3_121 (Nat.sub p 3872)) (Nat.blt p 3904)) (cc_3_120 (Nat.sub p 3840)) (Nat.blt p 3872)) (cc_3_119 (Nat.sub p 3808)) (Nat.blt p 3840)) (cc_3_118 (Nat.sub p 3776)) (Nat.blt p 3808)) (cc_3_117 (Nat.sub p 3744)) (Nat.blt p 3776)) (cc_3_116 (Nat.sub p 3712)) (Nat.blt p 3744)) (cc_3_115 (Nat.sub p 3680)) (Nat.blt p 3712)) (cc_3_114 (Nat.sub p 3648)) (Nat.blt p 3680)) (cc_3_113 (Nat.sub p 3616)) (Nat.blt p 3648)) (cc_3_112 (Nat.sub p 3584)) (Nat.blt p 3616)) (cc_3_111 (Nat.sub p 3552)) (Nat.blt p 3584)) (cc_3_110 (Nat.sub p 3520)) (Nat.blt p 3552)) (cc_3_109 (Nat.sub p 3488)) (Nat.blt p 3520)) (cc_3_108 (Nat.sub p 3456)) (Nat.blt p 3488)) (cc_3_107 (Nat.sub p 3424)) (Nat.blt p 3456)) (cc_3_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_3_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_3_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_3_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_3_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_3_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_3_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_3_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_3_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_3_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_3_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_3_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_3_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_3_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_3_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_3_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_3_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_3_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_3_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_3_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_3_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_3_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_3_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_3_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_3_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_3_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_3_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_3_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_3_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_3_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_3_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_3_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_3_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_3_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_3_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_3_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_3_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_3_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_3_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_3_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_3_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_3_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_3_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_3_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_3_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_3_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_3_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_3_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_3_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_3_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_3_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_3_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_3_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_3_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_3_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_3_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_3_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_3_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_3_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_3_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_3_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_3_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_3_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_3_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_3_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_3_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_3_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_3_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_3_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_3_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_3_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_3_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_3_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_3_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_3_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_3_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_3_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_3_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_3_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_3_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_3_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_3_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_3_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_3_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_3_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_3_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_3_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_3_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_3_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_3_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_3_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_3_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_3_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_3_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_3_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_3_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_3_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_3_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_3_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_3_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_3_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_3_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_3_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_3_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_3_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_3_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_3_0 p) (Nat.blt p 32)
def f_3 : Nat → Nat × Nat := unpackForestF 0xa38948a38944a2424fa37948a3735ca2424ba35929a35825a24249a24247a3424ca33b54a24243a32248a32244a2414fa31248a30a5ca2414ba2f13ea2f015a24149a24147a2d94ca2d254a24143a2404fa2b95ca2404ba24047a29a50a29950a28346a28241a28141a24045a2704ca24954a2483ca24834a2482ca24824a24043000b4fa0d45fa21b46a21b45a21845a0d45ea20356a20355a0d45da0d356a0d34ea0d23fa1db4ca0d23ba1bc5ea1b929a1b825a0d239a0d237a1a23ca19b44a0d233a0d13fa1824ca0d13ba1645ea1613ea16015a0d139a0d137a1493ca14244a0d133a0d03fa1294ca0d03ba0d037a11044a0f45ea0f34da0f231a0f131a0d035a0e03ca0d944a0d033000b4b9f134fa0b8359f134e9f134ba0a45e9f13499f125fa0736ca07128a07a5ca071249f125b9f1257a05a5ca053649f1253a02c5ea02929a03120a028259f12519f115f9ffa6c9ff93ca0015c9ff9349f115b9f11579fe15c9fda649f11539fb45e9fb13e9fb9309fb0159f11519f105f9f6b5e9f90349f6b4e9f81289f6a599f713c9f69599f105d9f596c9f105b9f326c9f32609f316c9f31609f10579f205c9f19649f1053000b479f036c9184579ec35e9ec35d9ee0459ec35c9ec2519ec1519ec05d9184569ea35e9ea35d9ea35c91845591835f9e83519e834691835e9e745691835d9e646491834f9e53549e3c5d9e3b559e3b4d91834e9df4569df4559e1b449df35e9df35d9df2499df1499df04591834d9dc9389dc9349dc8389dc83491823f9da1389da1349da0389da0349d9b4c91823b9d8b5c9d5c569d7b5c9d5c559d5b5d9d5b4d9d5a4191823a9d39299d41209d38259182399c7b4f9c7b4b9c7b479c7a439c7a339cfa5c9cfa4c9c792f9c792b9c79279cda349c79239c782f9cc04c9c782b9ca93c9ca9309c78279c805c9c804c9c802c9c80249c78239182389182379c625c9c2c569c525c9c2c559c2b419c2a5d9c2a4d9c2a3e9182369c034f9c034b9c03479c03439182349bf23c9bab449baa3c9bda349ba9289bca349ba9249ba8289bb2349ba8249182339b5a489b5a449b5a389b5a349b7a389b58389b61389b61349b583491813f9b1b489b1b449b22389b22349b20389b20349b1a4c91813b9b0b5c9a74569afb5c9a74559a735d9a734d9ad0389ad0349a723d9a723a9a72399a72389a72369a72359a9a319a72349a80289a80249a72319a714191813a9a513e9a59309a501591813999934f99934b99934799914399913399912f9a095c9a094c99912b99912799f23499912399901f99d84c99901b99c23899c23099901799985c99984c99983c999834999013918138997a38997a34918137996a5c989c56995a5c989c55989b41989a5d989a4d989a3e99223c99202498992d98992a98992999023198992898992698992598bb4d98bb4a98bb4698bb4598ba3198b93198992498a13c98a01498992191813698634f98634b98634798692898692498634391813498513497c34898413c97c34498313c97c24498213497c13c98113497c13497fa3897fa3497c12c97ea3897c01897ca3897ca3497c93497c014918133973a48973a44973a38973a34978a38978a34973948977128977124973944975a38975a3497393897412897412497393491803f970b48970a4897123897113897094c91803b96fb5c963c5696eb5c963c55963b5d963b4d963a3a963a39963a38963a3696a928963a3196923896923496393a96393996393896692896692496393696593c96393196423896413896384d91803a961b4f961b4b961b4791803895f23895f23495f13895f13491803795e25c941c5695d25c941c55941b4d941a5d941a4d941a3e95923c95902895902494192d94192a941929955b4a955b46955a3d95593194192894192694192595134d95134a95134695134595123195113d94192494f81894f81494192194da3c94d92894d92494182d94c12894c12494182a94182994934a94934694923d949031941828947818947814941826941825943b4d943b4a943b46943b45943a3194393d94182494202c94202494182191803693c45a93fb5c93f85c93c45693e84493c34d93d92893c23193c93c93c131918035923b4f923b4b939939939839923b4a923b47936b4e936a4d936941936841923b46934128934124934028934024923b43923a4f923a3f931345931139931039923a3d93024c92392f92392b92d35092d34092d03c92d03092392792a95c92a94c92a81892a814923923929a4c92382f92382b926b50926b4092693c92693092382792405c92404c92402c924024923823918034922834918b48921824918a4892083c91894491f13891f03491883c91d93891d83491883491c23891c03491882c91aa3891a83491882491923891913891881c918033000b439172488fcb5f8fcb5b8fcb57911c64911a389141449119389132489119349123549118348fcb5390f45e91003490f45290f1398fcb4990cb4e90d83490cb4290c9518fcb4590b14e90b1468fc94990a24890234f90234b90234790723890713490703490234390514c90514490501490214390213f90213b90213790295c9021338fc9488fd24f8fd24b8fd2478fdb548fda4c8fd9288fe2448fd8248fd2438fc944000a4f8e045f8e045b8e04578f91488f91448f90448e04538f6b458f6a458f69498f69488e035e8e024f8f345a8f34568f323a8f31398f30358e024e8f035c8f024c8f124c8f01288f01248e024b8e02478ed35a8ed3568ed1418ed04d8e02468ec24c8eb3548eb24c8e02438e023e8e925c8e92548e012f8e824c8e7a3c8e012b8e594e8e59468e58158e01298e01278e412c8e3a348e01238e002f8e00278e0a4a8e0a428e09218e0025000a4b8df1498c5b5d8dd9288dd9248dab4b8dcb548da93f8da93b8da9378da9338c5b5c8d99398c5b518d5b4b8d593f8d593b8d59378d61548d60148d59338c5b508d446c8d43608c5b4f8d1c6c8d1c608d23508d1a388c5b4b8cf35c8cf3508cfb5c8cf2608c5b478c7c6c8cda508c7c548c7b6c8cc35c8c7a388cb35c8c79388ca35c8c79348c835c8c89408c83448c78348c5b438c614e8c61468c5951000a4789cc5f8c424489cc5b8c326c89cc578c11488c11448c104489cc538bdb498bf1348bf0348bdb418bda5d8bda5c89cb5689ca4f8b9c5e8bb1348bb0348b9c528b99398b983589ca4e8b835c8b824c89ca4b89ca478b235e8b59348b58348b23528b41248b40248b3a408b22568b21418b204d89ca468b124c8ad3548b02448ad24c8ad1288aea448ad1248ada448ad02489ca4389ca3f8aba3d89ca3e8aaa4689ca3d89c92f8a923c89c92b8a635a8a63568a614e8a61468a601589c92989c9278a492c8a1a348a195c8a31248a19548a21248a181489c92389c82f89c82789d35a89d24a89d24289d94c89d94489d12189c825000a43891c5f89b238891c5b891c57897d64897a38897938897934897834891c53895b59895b51895949891b5e893b49893b41893951891b5689215e892156891939000a3f83b45f88eb4a88eb4688ea4688e84583b45e83b45b83b45788b94888b94488b84483b453880c5d880b4a880b46889238880a46880a45887b4488094a88623488613488094688084a882a38882a3488293488283888283488084688084588113688084483b45287fa5c83b35b87bc5e87e04487bc5287ba4e87ba4d87ba4587ba3583b35a877351877350879b5c87734e87835c87803487734287725d83b35687625c83b353874b56874a3583b34e871c6c871b68871b5887195887195483b25f86935d86935586925a86925986925186924a86924686d24886914a86914986b24a86b24686914886a13886914686904583b25e865b6c865a54865a4c866a5c86592886592483b25b85dc5e86404485dc5285da4585da3d86224485d92a85d92985fb4e86003485fb4285d92885e93c85d92685d82583b25a85c45c85c35883b25785b128854c5e854b5e859b5c854b4e854b4d858250854b45857034854b42854a49854a4185495185485d83b256853a5c85236485225485224c83b25384d35a850a5c84d35684d25d84f25c84d24584d23d84d12984d02583b25283b23e84b26c84b26483b12f84a25c849a3c83b12b843c5e848044843c52843b5a843b5684625484395e845034844b4084395684381583b12983b12784212c841a3483b12383b02f83b02783bc5e83f04483bc5283bb5a83d84483d45083ba5a83ba5283b92183b025000a3b83a13982b45a83913982b452836c68836c60836c58836a5882b35f835b5c82b35b83346083345883345083326082b35782fc6482fb5c82fa3882f93882f93482f83482b35382dc5282da4d82da3e82b25a82bb5a82b95e82b95682b141000a3782a2547c5c5f8282468282458280457c5c5e82745c7c5c5b82626c7c5c578241488241448240447c5c53823254818c5d818b4a818b46821238818a4682024481894a81ea3481e93481894681884a81b23881b23481b13481b03881b03481884681884581913a8191368188447c5c52817b547c5b5b816b547c5b5381524d81524c7c5b46814044813c607c5a5f80eb5981193481183480eb5180ea5980ea5180ea4980e94980e8457c5a5e80c36c80c25c80c24c80c23c7c5a5b805c5e80a844805c52809a4c805b46805a56805a4e805a4d805a3e805a3d8059298058257c5a5a803c6c804044803c507c5a577f245e7f23527f234e80134c7f23497ffb5c7ff8347f23427fe1347fe0347f23417f634e7f634d7f623a7f62367f613a7fa9247f61367f603a7f79287f79247f78287f78247f60367f60357f60347f23407f22517f4a4c7f22497f22417f22367f21517f205d7c5a567f125c7ec3647ec25c7efa547ec24c7ec23c7ec1287eda547ec1247eca547ec0247c5a537de25e7de25d7de24e7de24d7de23e7de23d7de23c7e7a3c7de12a7de1297de1287e495c7e494c7e493c7de1267e323c7e31287de02a7e015c7e014c7e013c7e00187e00147de0267de0257de93d7de0247c5a527c5a3f7d945e7d94527d935a7d925e7d925a7d92567d92527d923d7c5a3e7d645e7d78447d64527d625a7d62567c5a3d7c592f7d4a3c7c592b7d145e7d30447d14527d115e7d11567d10157c59297c59277cf92c7cca347cc96c7ce1247cc9647cd1247cc8147c59237c582f7c58277ca8447c645e7c98447c64527c625a7c81287c62527c695c7c69547c61217c5825000a337c494879835f79835b7983577bf4647c22447bf2387c12487bf2347bf1387bfb547bf0347983537bcc5e7bd8347bcc527bca397983497ba34e7bb0347ba3427ba2517983457b914879825f79825b7b736c7b73607982577b5b647b59287982537b335e7b33527b324e7b32467982497b21487a834f7a834b7a83477af2347af1387af0347a83437adb5c7adb507a82477ab14c7ab1447ab12c7ab0147a82437a823f7a823b7a82377a8a5c7a82337982487a323f7a323b7a32377a3b447a3a5c7a39287a42347a38247a32337982447a1b547a1a5879823f79eb5879ea5879ea5479f24879e92879823b79c46879c46079c45879c258798237798b58798a6c79a248798a64798a58798a5479823300094f769c5f769c5b769c57794b48794b44794844769c53769b5f769b5b79246c792460769b57769b5378fa4878f94878f944769b4f78d36c78d36478d13878d134769b4b78b25078b15c78b150769b47789238789138789134769b43786b45786a49786a48786945769a5e76994f78245a78245678224978224178223978213a78203576994e77f25c78094c77f14c77f14477f13c76994b76994777b35a77b35677b24177b23977b23177b04d76994677a14c77925477913c76994376993f77335a77735077335677334e77334277324e77324a77324677324277302576993e77024c77193c77015c77015477013c76993b76993776e93c76da4476d93c76993376992e76981f76981776a14a76a14276a13276981500094b768a4973035d76713c76713476434b76635476423f76423b76423776423373035c76323973035175f34b75f23f75f23b75f23775fa5475f82475f23373035075dc6c75db6073034f75b46c75b46075bb5075b13873034b758b5c758b5075935c75896073034775146c75715075145475136c755b5c751238754b5c751234753b5c751138751b5c752040751b4475103473034374fa4e74fa4673025174c46c74c36c74c36074cb5c74cb5074c14873024f74946c749460749360749b5074912873024b74835c743b6c74735c743b6074635c743b5c74535c743b50743a50743960730247740c6c740c60741b40740b54740a6c73024373dc6c73dc6073db6c73e35073d93873023f73b46c73b46073b26c73b26073023b736c60736c58736c50738b50736b6c736b6073735c736940730237730c6c730c60730a6c734024730a60733350730a5c732340730a547313507309287302330009476f345f72e9446f345b72d96c6f345772bb4872bb4472b8446f34536f335f72a1346f335b72846c72846072816c6f33576f33537261487261446f334f72336c7233647232387231387231346f334b72115c7218147211506f334771f93871f9346f334371ab4971da3471d83471ab4171aa4d71c35071aa4571a95d71a95c6f32566f314f715c5e718234718034715c52715a4d715a45715a397158356f314e71425c71413c6f314b6f314770d35e711a3471183470d35270d24170d23d70d23570e92470e82470e24070d15670d04d6f314670c14c70825470814c70a94470814470994470813c7089447080146f31436f313f70235e70235270234a70234670224e70224a7022467022427021567020256f313e70024c70093c70013c6f313b6f31376fe93c6fb2446fb15c6fd1346fb1546fb13c6fb9346fb0146f31336f312f6f992d6f312e6f81466f813e6f312d6f301f6f30176f3a5a6f394a6f39426f414c6f41446f39326f30150009436da45f6f19386da45b6da4576ee5646ee2386ee2346ee1386ee0346da4536ec3596ec3516ec2496da35e6ea3496ea3416ea2516da3566e8b546e89586da25f6e72446e71286da25b6e546c6e54606e536c6da2576e325c6e32546e32446da2536e21386da24f6da24b6da2476dfb546df9286da2436dab5a6de3506dab566dab4e6dab426daa5e6daa5a6daa566daa526da23900093f67245f6d724a6d72466d71466d704567245e67245b6724576d43486d43446d40446724536c945d6c934a6c93466c924a6d0a386d0a346c92466cf2346cf1386c91466c91456c904a6cb2386cb2346cb1386cb1346cb0346c90466c90456c98366c90446724526c72586c71586c715467235f6c4b5c6c4b546c49386c493467235b6c246c6c24606c216c6c21606723576c02386c01386c013467235367234f67234b6723476723436bd15c67225b6b945e6bb8446b94526b914e6b914d6b91456b912567225a6b4b516b4b506b735c6b4b4e6b5b5c6b58346b4b426b495d6722566b395c6722536b23566b213567224e6af46c6af3586af3546af2686af25867215f6a5b5d6a5b556a5a596a5a516a5a4a6a5a496a5a486a5a466aa2486a595a6a59596a59516a7a486a7a446a594a6a69386a59466a584567215e6a226c6a21546a395c6a214c6a21446a213c67215b69a45e6a084469a45269a14569a13e69e94469a13d69cb4e69d03469cb4269a13c69a13569b23469a12d69a01567215a698c5c698a5867215769793c69045e69035e69635c69034e69034d69495069034569383469034269025169024969024169014969014169005d67215668f15c68da6468d95468d93c672153688a5a68c15c688a5668895d68a95c68894568893e68892d68881567215267213f67ec5e68684467ec5268594867eb5e67eb5267eb4a67eb4667ea5e67ea5a682034681b4067ea5667ea5267e95a67f94c67e95667e82567213e67ba4c67d13c67b96c67b96467b93c67213b67213767a13c67924467913c67213367212e67201f672017672c5e676044672c52672a5a67484467445067295a67295267293267201500093b67123965045a67023965045266dc6866dc6066dc5866d95865035f66cb5c65035b66a46066a45866a45066a160650357666c64666b5c666a38666a3466693866683465035366446866446066445866415865025f66325c65025b65fc6065fc5865fc50660b5065fb6c65fb6065025765d25c65d24c65d24465d128650253658b5a65bb5c658b56658a5e658a5a658a56659024658a52650241657b5c65023f65635065612865023b654a4065495065023765334465325c650233650c52650a4165094d65093e65015a00093764f1545d545f64d14664d14564d0455d545e64c45c5d545b64b16c5d54576493486493446490445d545364815463dc5d63db4a63db4663da4a645a3463da46643a38643a3464393863d94663d84a64023864023464013864013464003463d84663d84563e03a63e03663d8445d545263ba5863b95863b9545d535f638b5c638b54638a386389386389345d535b635c6c635c6063596c6360146359605d53576341386341345d53535d534f6329345d534b63195c5d53475d53436302545d525b62f2545d525362ca3d62ca3562c94d62c94c5d524662b84462b4605d515f624b59629234629034624b51624a5d627b50624a55624a496249596249516249496248455d515e62226c62215c62213c62212c5d515b61bc5e62084461bc5261f94c61ba4661b95661b94e61b94d61b93e61b92e61b92d61b8155d515a619c6c61a044619c505d515760645e60635260634e61734c606349615b5c61583460634261423461403460634160c34e60c34d60c23a60c23660c13a61092460c13660c03a60d92860d92460d82860d82460c03660c03560c03460634060625160a94860624d609b5060624560615160814c60614960614160613660605d5d515660515c60026460015c60014c60315460014460215460013c60012c6009546000145d51535f215e5f215d5f214e5f214d5f213e5f213d5f213c5fb15c5fb14c5f21355f212e5f913c5f91345f212d5f212c5f713c5f712c5f201a5f405c5f404c5f403c5f40345f402c5f20165f20155f283d5f20145d51525d513f5eac5e5f00445eac525eab5a5eeb505eab565eab4e5eab425eaa5e5eaa5a5eaa565eaa525ea8255d513e5e924c5e913c5d513b5d51375e793c5e42445e416c5e61345e41645e413c5e49345e40145d51335d512f5df45e5df4525df25a5df15e5df15a5df1565df1525df12d5d512e5dc45e5dd8445dc4525dc15a5dc1565d512d5d501f5d50175da0445d5c5e5d90445d5c525d595a5d793c5d59525d615c5d61545d59325d50150009335d3a545d39585b4c5f5d2a445b4c5b5d13605d126c5b4c575ceb485cea445ce9485ce8445b4c535cd9285b4b5b5cc9285b4b535cb9285b4b4b5ca9285b4b435c6b595c90345c6b515c6b495c6b455c6a595c6a515b4a5e5c235d5c23515c23495c3a385c38345c23415c22495c22415b4a565bcc5e5c08345bcc525bcb5e5bcb5a5bcb565be0345bcb525bca495bca415b4a4e5b745e5b745a5b74565b74525b735e5b8a385b88345b73525b72395b72315b4a465b525e5b52465b51255b495a00092f5b33585b3154593c5f5b2144593c5b5b0a605b096c593c575ae3485ae2485ae1445ae044593c535ad136593b5a5ac14c593a5b5ab14c593a535aa14c593a4b5a914c593a435a4b595a78345a4b515a4b495a4b455a4a4a5a49595a495159395e5a035d5a03515a03495a19385a18345a03415a01495a014159395659ac5e59e83459ac5259ab5e59ab5a59ab5659c03459ab5259a94959a94159394e594c5e594c5a594c56594c52594b5e596938596834594b52594a5a59493959493159394659392e00092b592b5857fc5f591b4857fc5b58fb6058fa6058f96057fc5758d34858d24858d14858d04457fc5358c03458b24e58b24657fb5a589a4e589a4657fb52585c5e588044585c52585a5e585a5a585a56585a5257fb4a58045e58404458045258025e58025a582034581b4058025658082458025257fb4200092757d35857d25857d15857d1544c845f57b94857b9444c845b57996c57a0145799604c8457576b48576a485769485769445768444c84534c835b57423a5742365741364c835a57315d4c835657234c4c83534c834b4c83434c825b56db5a56db5656da3d56da3556d9264c825a56ba4a56ba4656b95d4c825656aa3c4c82534c824b4c8243568a48561b4f561b4b56615c566814566150561b47563a38563938563934563834561b43561a4a56224656192d4c823455eb6855ea6855f25855f24855ea344c815f55635d55635555634955634555625a55625955625155624a55624655615a556159556151557a4855614a5561465560454c815e55513c552b44552a6c55294c55293c55292c4c815b54e15654e14e54e14654e13e54e13d54e12e54e12d54e0154c815a54846c54c844548460548358548258548b5c54a034548b50548a58548a485482344c8157537c5e537b5e537b5d545835537b5c544834537b52543834537b5153d23a53d23653d13a53d13653d03a53e92853e92453e82853e82453d03653d03553d034537b5053c350537b4d537b4553a928537a49537a4153913c53794953794153785d4c815653693c52e34453523453515c52e26453423452e15c53223453292453215452e15452e14c52e13c52e12c52ea3452f12452e95452e0144c815351635a52c95c51635651625a52aa4452a95c51625651615e51615d51614e51614d52783551614c51614652615c516145522a4a522a4652294a52393452294652283d51614451613e52114451613d51612e51f94451612d51e14c51e14451601a51b05c51b04c51b04451b03c51b02c516016516015516a4a516a4651694a51813451694651683d5168355160144c81525152344c814f50ec5a50ec5650eb5e50eb5a50eb5651183450eb5250ea4950ea4150e94950e94150e8354c814e50d93c50b34450b25c50b14c50b13c50b12c4c814b4fec5e5098444fec524feb5a50815c4feb564fea5a50695c4fea565052485051484fe95e50393c50392c4fe95a4fe9565020144fe9524fe9464fe93e4fe93d4fe92e4fe92d4fe8154c814a4fda344c81474f045e4f045a4fbb5c4f04564fa8344f04524f9b4c4f035a4f8b504f03564f034e4f025a4f68244f63404f02564f51284f02394f02314f015a4f30244f2b404f01564f193c4f01394f01314f004d4c81464ef13c4e6b444eda344ed94c4e6a544eca344e696c4eaa344eb1244ea9444e69644e694c4e693c4e692c4e72344e79244e71444e68144c81434e59444ce45e4e48444ce4524ce15e4ce15d4ce15c4e19544e18144ce15a4dfb504e00344dfb404ce1564ce1554dd34e4dd8344dd3424ce1544da15c4da14c4da13c4da12c4da0144ce1524ce14e4d89544ce14d4ce13e4d71544ce13d4ce12e4d59544ce12d4d415c4d41544ce01a4d105c4d10544d104c4d103c4d102c4ce0164ce0154ceb4e4ceb424ce83d4ce0144c81424c801f4c80174c8b5a4c8a5a4c895a4ca14c4ca1444c89524c894a4c89424c801500092349bb5f49bb5b49bb574c52384c513849bb534c404449bb4f4c345c49bb4b4c0c5e4c0c524c0a394c093949bb4949bb474bdb4e4bdb424bda514bd95149bb454bcb5c4ba4544ba2384ba1384bab444ba03449bb4349ba5b49ba5349ba4b4b63524b624e4b62464b612949ba494b502449ba434b0b584b0a6c4b0a644b29484b0a5c4b19284b0a584b0a5449ba3b4ada6c4ada644ada5c4ada584ada5449ba3349b95b49b95349b94b4a9a524a994e4a99464a993e49b9494a881449b9434a42584a416c4a41644a62484a415c4a513c4a41584a415449b93b4a116c4a11644a115c4a11584a115449b93349c35849c25849c16c49c16449c15c49c15849cb5c49cb5049c15449b92300084f48a45f49a14448a45b49916c48a457496564496348496248496c5449614448a453494b4549484648a15e48a056492c5a492c5648a04e490b4f491034490b4b48a04c48f35a48f35648a04648d25048d15048d05c48ab4748b23848b13848b03448ab4348a04400084b450b5f488249488149450b5d48746c450b5b485a60485960450b57483b5c483a50483950483464450b53481239481139481036450b5148046c450b4f47e46c47e46047e034450b4b47c35c47c35047c06c450b4747a36c47a23847a138450b43450a5b450a5347724e477246477129450a51475b60475824450a4b450a4347146c47146047126c47126447126047125c471254450a3b46a46c46a46046a36046a26c46e15046a26446d12846a26046a25c46bb4046a25446aa5046a024450a3345095b45095346714e46714646713e450951465a6046581445094b45094346146c46146046116c46116446116046115c46115445093b45a46c45a46045a26045a16c45e25045a16445d13c45a16045a15c45bb4045a15445a95045a014450933452b60452a6045296c45735c45735045296445594c45594445296045295c453a4045394045295445281445092345084f45123545084e00084744f95442c45f44e84442c45b44d86c42c45744a56444c03444a34844b02444a24844a14442c45344885e44885c42c15644784642c05e44545e445a3844593844545242c04e442347442a3844293844283444234342c04c43f35e44023844013843f35243f05642c04643e04443cb4f43cb4b43c84642c04443934f43934b43934743993843983443934342c03c434b4f434b4b434b47435454435238435138435034434b4342c03443134f43134b431347431a3843183443134342c02c42cb4f42cb4b42cb4742d45442d23842d13842d03442cb4342c0240008433ad45f4293464293454292494291493ad45e3ad45b425b45425a3942593942583a4258363ad45a3ad45742245e42235e42235d4222514221513ad456420a384209383ad453414b5d414b4541eb44414a3a414a39414a38414a3641b34441b23841b23441493a41493941493841892841892441493641483a4152444151284151244150284150244148363ad4524134684134603ad35f40f35a40f35940f35140f34a40f34640f24940f1493ad35e40dc6c40d8343ad35b40a45e40a45240a34d40a23940a13940a0363ad35a408c58408c503ad3573fcc5e3fcb523fcb4e3fcb49405b5c3fcb423fcb413fe34e3fe34d3fe23a3fe2363fe13a4019243fe1363fe03a3fe9283fe9243fe8283fe8243fe0363fcb403fca513fc9513ad3563fbb5c3f94643f92383f91383f9b543f90343ad3533ed45a3f7b5c3ed4563ed35d3ed34d3ed23a3ed2393ed2383ed2363f32383f32343ed13a3ed1393ed1383f09283f09243ed1363eda4c3ed9283ed9243ed8283ed8243ed0363ad3523ea25c3ea2543eb1383ea24c3ea2443ad25b3e7a5c3e7a543e7a4c3e7a443ad2533ad24b3e1c5e3e1c523e1b5a3e49483e1a5e3e39283e1a5a3e1a563e1a523e19293ad2493ad2433db45e3db4523db25e3db25a3de3403db2563dd1283db2523db23d3db1293db0263ad2413da3503ad23b3d445e3d44523d435a3d43423d71483d425e3d61283d425a3d42563d42523d41293ad2393d30243ad2333d015c3d01543d12383d014c3d01443ad15b3cd95c3cd9543cd94c3cd9443ad1533ad14b3c7c5e3c7c523c7a5a3caa483c795e3c993c3c795a3c79563c79523c793e3ad1493ad1433c145e3c14523c115e3c115a3c43403c11563c313c3c11523c113e3c112d3c10163ad1413c02503ad13b3ba45e3ba4523ba25a3ba2423bd2483ba15e3bc13c3ba15a3ba1563ba1523ba13e3ad1393b90143ad1333b33483b32483b315c3b31583b31543b515c3b51543b31503b314c3b31483b31443ad1233b0c583b0c543b0b6c3b0b643ad05f3adc6c3adc603adb5c3ae3403adb543ad05700083f3aba493ab94935634f3a745e3a745d3a72393a71393a70363a70353a7b4d3a703435634b3a434e3a58343a43493a42513a41513563473a335c38e4563a235c38e4553a0b4e3a0b4d38e45438e35d38e34d39ec5438e23a38e23938e23839cc5438e23639ac5439aa3839aa3438e13a38e13938e138397454397128397b4439712438e136392454395b44392128394b44392124393b44392028392b4439202438e03639145438e03538eb4d38eb4638eb4538eb4438e03435634338c93838c83438b24e38b24638b12935624b38a03438824e38824638823d38812935624338245e38684438245238235a38514838225e38412838225a38225638225238212935623b37a45e37a45237a25e37f82437a25a37eb4037a25637d12837d02437a25237a23d37a12937a02637aa3a37a024356233378a3837883437714e37714637713e35614b37603437414e37414637413e37412d35614336e45e37284436e45236e25a37124836e15e37013c36e15a36e15636e15236e13e35613b36645e36645236615e36b81436615a36ab4036615636913c36901436615236613e36612d36601636693a36601435613335b35a35b34a35b25a35b24a35b15e35b15a361b5c361b5035b15635f94c35f94435f81435b15235e83435b14e35b14a35b14635b95c35b95435b81435b14235612335935d35935535934535604f356b5d356b4d356b4535684e35604700083d355154348c5f348c5b35396c348c57351564351348351248351144348c5334fb5134f85e34895634db5a34db5634d83634894e34bb5d34bb5534b84634885e34a34d34a34534885634884634884400083b281c5f344b46344b45344a49344949344846344845281c5e34356c34335c281c5b341345341239341139281c5a33fa6033f960281c57334c5e334b5e334b5d334a5e33c45c33c35c334a52334a51334a5033995c33995033495e33745c33735c33725c33725033495233495133495033485e33485d281c56332b5c332a50332950330d64330b5c330a38330938281c5332435d32434e32434532434232db4432423a32423932423832423632a34432a23832a23432413a324139324138327928327924324136324a44324928324924324828324824324036281c52322468322460322054281b5f31c35a31c35931c35131c34a31ea5031e95031c34631c24931c14931c04a31c046281b5e31ab5c31ab4c281b5b31545e31545231535631534e31534d31523931513931503e31584c315032281b5a31345831345031306c281b5731234c305c5e305b52305b4e31034c305b4930f35c305b42305b4130934e30934d30923a30923630913a30b124309136309924309824309036305b40308450305a5130745030595130585e305852281b5630335c30334c303238303138281b532f3c5a300b5c300a503009502f3c562f3b5e2f3b5d2f3b4e2f3b4d2f3a3a2f3a392f3a382f3a362fb2382fb2342f393a2f39392f39382f89282f89242f39362f72382f71382f383a2f424c2f41282f41242f40282f40242f3836281b522f05682f05602f025c2f02542f024c2f0244281a5b2eb5682eb5602eb25c2ed9402eb2542eb24c2ec3502eb2442eb024281a53281a4b281a432e4c5e2e4c522e4b522e4a5e2e4a5a2e6b402e4a562e59282e4a522e4929281a412e33502e3024281a3b2db45e2db4522e14502db35a2db3422df9482db25e2ddc502de3402dd9282db25a2db2562db2522db1292db026281a39281a332d4c5e2d4c522d4a5e2d4a5a2d7b402d4a562d623c2d61282d4a522d4a3d2d4929281a312d15682d15602d115c2d11542d114c2d114428195b2cc5682cc5602cc15c2cea402cc1542cc14c2cd3502cc1442cc01428195328194b2819432c5c5e2c5c522c5a522c595e2c595a2c7b402c59562c693c2c59522c593e2819412c42502c401428193b2bc45e2bc4522c24502bc25a2bc2422c0a482bc15e2bec502bf3402be93c2bc15a2bc1562bc1522bc13e2bc0162819392819332b5c5e2b5c522b595e2b595a2b8b402b59562b713c2b712c2b59522b593e2b592d2819312ac3502ac2502ac15c2b2c582b2c502ac1542b115c2b11542ac1502ac14c2ac1482aea302ae9302ac1442ad15c2ad1542ac1402ac0142819232a8c682a8c602a8c582a8b582a93402a8b5428185f2a1c5e2a1c522a1b5e2a1b5a2a5b402a1b562a42382a41382a1b522a18562a184e2a183e2a183c28185a29dc6c29dc6429dc6029dc5829dc5029db6c29db60281857289b52289b51289b50289b4e289b4929a25c289b42289b41289a5e289a52289a5129735c289a4e296350289a4a295240289a4629325c293128293028289a4229135029114c29114428992928eb5028e94c28f23028e94428992128cb5028c84c28c84428982928a35028a04c28aa3028a04428982128185628183f28235e28235a28235628612828602828235228225a284a4828225628213928213128203928203128183e00083727ea4927e94927e84627e84527e8441a6b4f279c5e27d054279c5d279b4e27b824279a3927a81427993927983e1a6b4b26c34e26c34926c25e26c25226c251275b4e275b4926c25027415c27415026c15e272a5c272a5026c15226c151270b4e270b4926c15026e15c26e15026e05c26e05026c05e26c05d26ca3926c05c1a6b4726a35c26a25026a150248456267b5c267a5026795026785c24845525fb4e25fb4d25fa4e25fa4225fa4125fa4026394025f94e26224c26224025f94225f94125f94025f84e25f84d24845425e85424835d24834e24834d25c24025c14025bc5424823a248239248238259340259140258c54248236257240257140255c54255a38255a3424813a248139248138253340253140250454250128251230251130250b4425012424813624e24c24e14024e040248c5424892824c23024c03024bb44248924248828249a302498302493442488242480361a6b43244c59244c51244a4e24584c244a462449291a6a4b23cc5923cc5123ca4e240b50241b4024094024084c23ca4623ca3d23c92923c82623d34923d34123d24a23c8241a6a43232c5e232c5223ac50232b5a239948232a5e237450238340237128237024232a5a232a56235824232a5223292923282623324a23314a2328241a6a3b22945e22945222fc5023034022f83422935222e84422925e22925a22d34022925622b23c22b12822b02422925222a03422923d2291291a6a33225c59225c5122594e22684c22594622593e1a694b21dc5921dc5121d94e221b50222b40221a4022184c21d94621d93e21d92d21d81621e34921e34121e14a21d8141a6943213c5e213c5221bc50213a5a21aa4821395e21845021934021813c21801421395a21395621681421395221393e21381621414a21404a2138141a693b20a45e20a452210c5021134021082420a25220f84420a15e20a15a20e34020a15620c13c20c12c20c01420a15220a13e20a82420a12d1a69331f735a1f73421f725a1f72422070441f715e2060141f715a204b5c204b501f715620294c2029442028141f71521f714e2010141f714a1fd4581fd4501ff3401fd2301fe3401fd1301fd04c1f71461fb95c1fb9541f71421f70161f7a4a1f7a321f794a1f79321f784a1f78321f70141a69231f53591f53511f53491a684f1ed34f1ed34b1f2a501f29501ed3471f12401f11401efc541efa381ef9381ed3431ed0461edb4a1edb461ed03e1a684a1e735d1eb2501eb1501e73551e73511e73491e8a401e89401e84541e73411e704e1a68471c624b1c62431c62411c623f1e43501c623b1e234e1e23421e223e1c62391df2401e0a401df1501dfa401df0501c62371dd25c1dd1281dd0281c62331d724e1d724d1d723e1d723d1d712a1d71261d91241d702a1d78181d78141d70261c62311c614b1c61431c613b1c61331d295c1d29541d294c1d29441c612b1d03501d014c1d0a301d01441c61231c604b1c60431c603b1c60331cb85c1cb8541cb84c1cb8441c602b1c93501c904c1c9a301c90441c60231c685c1c68541c684c1c68441c60131a68461bcc5e1bcc5a1c3a501c39501bcc561c22381c21381bcc521bcb5e1bcb5a1c03401bcb561bea381be9381bcb521bc85e1bd2441bc8561a683f1bba441a734f1a734b1b925c1b91501b90501a73471b79281b78281a73431a724f1a724b1b523e1b523d1a724a1a72471b2b4e1b2a391b2a311a72461b11281b10281a72431a714b1af13c1af1341a71431a713b1a71331a712b1a71231a704b1ab03c1ab0341a70431a703b1a70331a702b1a70231a783c1a78341a70131a683e0008351a585418945f1a483c1a414418945b1a306c1894571a205c1a05641a03481a02481a014418945319d35a19e85c19d35619d04e19d04c18914619b35919b35119b34918905e19735d197355197351197349197341197a48197036189056190c5e190c5a190c56194238194138190c52190b5e190b5a192340190b56190b5219083618904e189b4f18f034189b4b189b4718bc5418ba3818b93818c34418b834189b4318a24a18a24618983618904c000833187b58187a58166c5f186a48166c5b185a60166c57183348183248183148183044166c53182026166b5a17f24e17f24617f23d17f12917f026166a5a17bb5a17ba4e17ba4617ba3d17b92917b826166a52174c5e17a044174c52174b5a178948174a5e177928174a5a174a56174a52174a3d174929174826166a4a16d45e17304416d45216d25e16d25a171034170b4016d25616f92816d25216d23d16d12916d93c16d026166a4216b94c16b93c16695b16a14c16a13c16695316894c16893c16694b16714c16713c16694300082f165854145c5f164844145c5b16336016306c145c57160b48160a48160944160844145c5315f34915f34514585e15db5d15db51145856157c5e157c5a157c5615b138157c52157b5e157b5a159340157b56158138157b5214584e152b4f152b4b152b47153454153238153138153b44153034152b4314584c14c45e14c45a15095014c45614f93814c45214c35e14c35a14db4014c35614c93814c35214584614634f14634b149a50149950146347148940146c54146a3814693814683414634314584400082b14435814425810245f14334810245b14236010245713f34813f24814013c13f14813f04410245313b45913d84413b45113c93813b24e13b24613b12910235a13845913845113824e13824613812910235213345e13684413345213594813325e13325a13325613325213312910234a12d45e13184412d45212d25e12d25a12d25612e23c12e12812e02412d25212d12910234212b35212b34a12b23d10225a12994c12993c10215b12794c12793c12781410215312614c12613c10214b12414c12413c12401410214312034f12034b120347120a3812093412083412034310213c11535a11525a11525211524a11d02411524211515e11515a11a35c11a35011a14011515611894c11894411515211514e11514a11514611595c115954115142102131114248102b4f102b4b102b47110a38110938110934110834102b43102a4a10f25810294f10e13c10294b10bb5c10c83410bb5010ba48102947107a5410794c10994410794410793c10814410781410294310293f10613c10293b10293710315c10315410313c1030141029331021300008271010540cac5f1000440cac5b0feb600fe86c0cac570fbb480fd0240fba480fb9440fb8440cac530f7b5d0f7b590f7b550f91380f7b510f7b490f7b450ca85e0f3b4f0f3b4b0f3b470f42380f41380f40340f3b430ca85c0ee35d0f21380ee3510ee34d0ee3490f02500ee3450eea380ee9380ee3410ca8560e9b4f0e9b4b0ec2500e9b470ea2380ea1380ea0340e9b430ca8540e345e0e345a0e34560e6a380e69380e34520e335e0e335a0e33560e3a380e39380e33520ca84e0df34f0df34b0df3470dfa380df9380df8340df3430ca84c0d845e0d845a0dd2500d84560dba380db9380d84520d835e0d835a0d83560d8a380d89380d83520ca8460d3b4f0d3b4b0d62500d3b470d42380d41380d40340d3b430ca8440cfb4f0cfb4b0cfb470d02380d01380d00340cfb430ca82c0cb34f0cb34b0cda500cb3470cba380cb9380cb8340cb3430ca8240008230c92580c915809f45f0c814809f45b0c716009f4570c4b480c4a480c49480c484409f4530c32380c313809f35b0c1a380c193809f3530c02380c013809f34b0bea380be93809f3430bd81609f25a0ba94e0ba9460ba93e0ba92d0ba81609f15a0b725a0b714e0b71460b713e0b712d0b701609f1520b045e0b58440b04520b025a0b42480b015e0b313c0b015a0b01560b01520b013e0b012d0b001609f14a0a8c5e0ae8440a8c520a895e0a895a0ac8340ac3400a89560ab13c0a89520a893e0a892d0a902c0a881609f14209fb5a09fa5a09f95e09f95a0a535c0a535009f9560a394c0a394409f95209f94e09f94a09f9460a095c0a095409f94209f81609f13200081f09e05407e45f09d04407e45b09ba6009b86c07e45709934809924809914409904407e453097b49097b4507e05e09635d09635107e05609045e09045a090456093a3809045209035e09035a091b40090356090a3809035207e04e08b34f08b34b08b34708bc5408ba3808b93808c34408b83408b34307e04c084c5e084c5a089250084c56088238084c52084b5e084b5a086340084b56085238084b5207e04607eb4f07eb4b08225008215007eb4708124007f45407f23807f13807f03407eb4307e04400081b07ca5807c95803945f07ba4803945b07aa60039457079a38077b48077a4807794807784403945307623807613803935b074238074138074034039353072a3807293803934b070a3807093807083403934306cc5906f04406cc5106e23806c94e06c94606c93e03925a069c59069c5106994e06994606993e039252064c5e068044064c5206724806495e06495a06495606495206493e03924a05ec5e06304405ec5205e95e05e95a05e95605f93c05f92c05f81405e95205e93e03924205ab4f05ab4b05ab4705b23805b13405b03405ab4303923804eb5a04eb5204eb4a05803404eb4204e95e04e95a054b5c055834054b50054a4004e95605294c05294405281404e95204e94e04e94a04e94604f15c04f15404f01404e94203923204da4803db4f03db4b03db4704a23804a13804a13404a03403db4303d94f04893c03d94b046b5c047034046b5003d947042a5404294c04494404294404293c04314404281403d94303d93f04113c03d93b03d93703e15c03e15403e13c03e01403d933039230039a52039a4a039a3203a94d03a945039a3003992d03915a00081703805400145f03704400145b035a6003586c001457034834032b48032a4803294403284400145302eb5d02eb5902eb5503023802eb5102eb4902eb4500105e02ab4f02ab4b02ab4702b23802b13802b03402ab4300105c02535d02923802535102534d025349027150025345025a38025938025341001056020b4f020b4b023150020b47021238021138021034020b4300105401a45e01a45a01a45601da3801d93801a45201a35e01a35a01a35601aa3801a93801a35200104e01634f01634b016347016a3801693801683401634300104c00ec5e00ec5a01415000ec5601223801213801203400ec5200eb5e00eb5a00eb5600f23800f13800eb5200104600a34f00a34b00c95000a34700aa3800a93800a83400a34300104400634f00634b006347006a3800693800683400634300103c001b4f001b4b004150001b47002238002138002034001b4300103400081300001f 13 11
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 5235 bds_3 (dagTraceF m_3 s_3 8 f_3) (cur_3 0) s_3 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_0 : treeBlockF 0 32 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_1 : treeBlockF 32 64 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_2 : treeBlockF 64 96 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_3 : treeBlockF 96 128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_4 : treeBlockF 128 160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_5 : treeBlockF 160 192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_6 : treeBlockF 192 224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_7 : treeBlockF 224 256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_8 : treeBlockF 256 288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_9 : treeBlockF 288 320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_10 : treeBlockF 320 352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_11 : treeBlockF 352 384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_12 : treeBlockF 384 416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_13 : treeBlockF 416 448 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_14 : treeBlockF 448 480 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_15 : treeBlockF 480 512 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_16 : treeBlockF 512 544 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_17 : treeBlockF 544 576 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_18 : treeBlockF 576 608 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_19 : treeBlockF 608 640 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_20 : treeBlockF 640 672 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_21 : treeBlockF 672 704 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_22 : treeBlockF 704 736 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_23 : treeBlockF 736 768 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_24 : treeBlockF 768 800 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_25 : treeBlockF 800 832 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_26 : treeBlockF 832 864 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_27 : treeBlockF 864 896 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_28 : treeBlockF 896 928 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_29 : treeBlockF 928 960 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_30 : treeBlockF 960 992 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_107 : treeBlockF 3424 3456 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_108 : treeBlockF 3456 3488 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_109 : treeBlockF 3488 3520 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_110 : treeBlockF 3520 3552 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_111 : treeBlockF 3552 3584 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_112 : treeBlockF 3584 3616 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_113 : treeBlockF 3616 3648 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_114 : treeBlockF 3648 3680 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_115 : treeBlockF 3680 3712 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_116 : treeBlockF 3712 3744 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_117 : treeBlockF 3744 3776 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_118 : treeBlockF 3776 3808 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_119 : treeBlockF 3808 3840 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_120 : treeBlockF 3840 3872 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_121 : treeBlockF 3872 3904 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_122 : treeBlockF 3904 3936 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_123 : treeBlockF 3936 3968 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_124 : treeBlockF 3968 4000 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_125 : treeBlockF 4000 4032 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_126 : treeBlockF 4032 4064 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_127 : treeBlockF 4064 4096 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_128 : treeBlockF 4096 4128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_129 : treeBlockF 4128 4160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_130 : treeBlockF 4160 4192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_131 : treeBlockF 4192 4224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_132 : treeBlockF 4224 4256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_133 : treeBlockF 4256 4288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_134 : treeBlockF 4288 4320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_135 : treeBlockF 4320 4352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_136 : treeBlockF 4352 4384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_137 : treeBlockF 4384 4416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_138 : treeBlockF 4416 4448 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_139 : treeBlockF 4448 4480 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_140 : treeBlockF 4480 4512 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_141 : treeBlockF 4512 4544 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_142 : treeBlockF 4544 4576 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_143 : treeBlockF 4576 4608 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_144 : treeBlockF 4608 4640 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_145 : treeBlockF 4640 4672 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_146 : treeBlockF 4672 4704 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_147 : treeBlockF 4704 4736 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_148 : treeBlockF 4736 4768 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_149 : treeBlockF 4768 4800 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_150 : treeBlockF 4800 4832 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_151 : treeBlockF 4832 4864 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_152 : treeBlockF 4864 4896 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_153 : treeBlockF 4896 4928 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_154 : treeBlockF 4928 4960 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_155 : treeBlockF 4960 4992 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_156 : treeBlockF 4992 5024 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_157 : treeBlockF 5024 5056 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_158 : treeBlockF 5056 5088 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_159 : treeBlockF 5088 5120 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_160 : treeBlockF 5120 5152 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_161 : treeBlockF 5152 5184 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_162 : treeBlockF 5184 5216 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_163 : treeBlockF 5216 5235 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
theorem nj_3_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_3_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_3_1 h1 h2)
theorem nj_3_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_1 (fun _ h1 h2 => treeBlockF_at nb_3_2 h1 h2)
theorem nj_3_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_2 (fun _ h1 h2 => treeBlockF_at nb_3_3 h1 h2)
theorem nj_3_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_3 (fun _ h1 h2 => treeBlockF_at nb_3_4 h1 h2)
theorem nj_3_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_4 (fun _ h1 h2 => treeBlockF_at nb_3_5 h1 h2)
theorem nj_3_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_5 (fun _ h1 h2 => treeBlockF_at nb_3_6 h1 h2)
theorem nj_3_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_6 (fun _ h1 h2 => treeBlockF_at nb_3_7 h1 h2)
theorem nj_3_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_7 (fun _ h1 h2 => treeBlockF_at nb_3_8 h1 h2)
theorem nj_3_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_8 (fun _ h1 h2 => treeBlockF_at nb_3_9 h1 h2)
theorem nj_3_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_9 (fun _ h1 h2 => treeBlockF_at nb_3_10 h1 h2)
theorem nj_3_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_10 (fun _ h1 h2 => treeBlockF_at nb_3_11 h1 h2)
theorem nj_3_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_11 (fun _ h1 h2 => treeBlockF_at nb_3_12 h1 h2)
theorem nj_3_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_12 (fun _ h1 h2 => treeBlockF_at nb_3_13 h1 h2)
theorem nj_3_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_13 (fun _ h1 h2 => treeBlockF_at nb_3_14 h1 h2)
theorem nj_3_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_14 (fun _ h1 h2 => treeBlockF_at nb_3_15 h1 h2)
theorem nj_3_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_15 (fun _ h1 h2 => treeBlockF_at nb_3_16 h1 h2)
theorem nj_3_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_16 (fun _ h1 h2 => treeBlockF_at nb_3_17 h1 h2)
theorem nj_3_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_17 (fun _ h1 h2 => treeBlockF_at nb_3_18 h1 h2)
theorem nj_3_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_18 (fun _ h1 h2 => treeBlockF_at nb_3_19 h1 h2)
theorem nj_3_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_19 (fun _ h1 h2 => treeBlockF_at nb_3_20 h1 h2)
theorem nj_3_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_20 (fun _ h1 h2 => treeBlockF_at nb_3_21 h1 h2)
theorem nj_3_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_21 (fun _ h1 h2 => treeBlockF_at nb_3_22 h1 h2)
theorem nj_3_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_22 (fun _ h1 h2 => treeBlockF_at nb_3_23 h1 h2)
theorem nj_3_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_23 (fun _ h1 h2 => treeBlockF_at nb_3_24 h1 h2)
theorem nj_3_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_24 (fun _ h1 h2 => treeBlockF_at nb_3_25 h1 h2)
theorem nj_3_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_25 (fun _ h1 h2 => treeBlockF_at nb_3_26 h1 h2)
theorem nj_3_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_26 (fun _ h1 h2 => treeBlockF_at nb_3_27 h1 h2)
theorem nj_3_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_27 (fun _ h1 h2 => treeBlockF_at nb_3_28 h1 h2)
theorem nj_3_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_28 (fun _ h1 h2 => treeBlockF_at nb_3_29 h1 h2)
theorem nj_3_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_29 (fun _ h1 h2 => treeBlockF_at nb_3_30 h1 h2)
theorem nj_3_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_30 (fun _ h1 h2 => treeBlockF_at nb_3_31 h1 h2)
theorem nj_3_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_31 (fun _ h1 h2 => treeBlockF_at nb_3_32 h1 h2)
theorem nj_3_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_32 (fun _ h1 h2 => treeBlockF_at nb_3_33 h1 h2)
theorem nj_3_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_33 (fun _ h1 h2 => treeBlockF_at nb_3_34 h1 h2)
theorem nj_3_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_34 (fun _ h1 h2 => treeBlockF_at nb_3_35 h1 h2)
theorem nj_3_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_35 (fun _ h1 h2 => treeBlockF_at nb_3_36 h1 h2)
theorem nj_3_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_36 (fun _ h1 h2 => treeBlockF_at nb_3_37 h1 h2)
theorem nj_3_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_37 (fun _ h1 h2 => treeBlockF_at nb_3_38 h1 h2)
theorem nj_3_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_38 (fun _ h1 h2 => treeBlockF_at nb_3_39 h1 h2)
theorem nj_3_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_39 (fun _ h1 h2 => treeBlockF_at nb_3_40 h1 h2)
theorem nj_3_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_40 (fun _ h1 h2 => treeBlockF_at nb_3_41 h1 h2)
theorem nj_3_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_41 (fun _ h1 h2 => treeBlockF_at nb_3_42 h1 h2)
theorem nj_3_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_42 (fun _ h1 h2 => treeBlockF_at nb_3_43 h1 h2)
theorem nj_3_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_43 (fun _ h1 h2 => treeBlockF_at nb_3_44 h1 h2)
theorem nj_3_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_44 (fun _ h1 h2 => treeBlockF_at nb_3_45 h1 h2)
theorem nj_3_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_45 (fun _ h1 h2 => treeBlockF_at nb_3_46 h1 h2)
theorem nj_3_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_46 (fun _ h1 h2 => treeBlockF_at nb_3_47 h1 h2)
theorem nj_3_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_47 (fun _ h1 h2 => treeBlockF_at nb_3_48 h1 h2)
theorem nj_3_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_48 (fun _ h1 h2 => treeBlockF_at nb_3_49 h1 h2)
theorem nj_3_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_49 (fun _ h1 h2 => treeBlockF_at nb_3_50 h1 h2)
theorem nj_3_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_50 (fun _ h1 h2 => treeBlockF_at nb_3_51 h1 h2)
theorem nj_3_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_51 (fun _ h1 h2 => treeBlockF_at nb_3_52 h1 h2)
theorem nj_3_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_52 (fun _ h1 h2 => treeBlockF_at nb_3_53 h1 h2)
theorem nj_3_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_53 (fun _ h1 h2 => treeBlockF_at nb_3_54 h1 h2)
theorem nj_3_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_54 (fun _ h1 h2 => treeBlockF_at nb_3_55 h1 h2)
theorem nj_3_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_55 (fun _ h1 h2 => treeBlockF_at nb_3_56 h1 h2)
theorem nj_3_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_56 (fun _ h1 h2 => treeBlockF_at nb_3_57 h1 h2)
theorem nj_3_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_57 (fun _ h1 h2 => treeBlockF_at nb_3_58 h1 h2)
theorem nj_3_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_58 (fun _ h1 h2 => treeBlockF_at nb_3_59 h1 h2)
theorem nj_3_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_59 (fun _ h1 h2 => treeBlockF_at nb_3_60 h1 h2)
theorem nj_3_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_60 (fun _ h1 h2 => treeBlockF_at nb_3_61 h1 h2)
theorem nj_3_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_61 (fun _ h1 h2 => treeBlockF_at nb_3_62 h1 h2)
theorem nj_3_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_62 (fun _ h1 h2 => treeBlockF_at nb_3_63 h1 h2)
theorem nj_3_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_63 (fun _ h1 h2 => treeBlockF_at nb_3_64 h1 h2)
theorem nj_3_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_64 (fun _ h1 h2 => treeBlockF_at nb_3_65 h1 h2)
theorem nj_3_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_65 (fun _ h1 h2 => treeBlockF_at nb_3_66 h1 h2)
theorem nj_3_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_66 (fun _ h1 h2 => treeBlockF_at nb_3_67 h1 h2)
theorem nj_3_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_67 (fun _ h1 h2 => treeBlockF_at nb_3_68 h1 h2)
theorem nj_3_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_68 (fun _ h1 h2 => treeBlockF_at nb_3_69 h1 h2)
theorem nj_3_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_69 (fun _ h1 h2 => treeBlockF_at nb_3_70 h1 h2)
theorem nj_3_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_70 (fun _ h1 h2 => treeBlockF_at nb_3_71 h1 h2)
theorem nj_3_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_71 (fun _ h1 h2 => treeBlockF_at nb_3_72 h1 h2)
theorem nj_3_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_72 (fun _ h1 h2 => treeBlockF_at nb_3_73 h1 h2)
theorem nj_3_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_73 (fun _ h1 h2 => treeBlockF_at nb_3_74 h1 h2)
theorem nj_3_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_74 (fun _ h1 h2 => treeBlockF_at nb_3_75 h1 h2)
theorem nj_3_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_75 (fun _ h1 h2 => treeBlockF_at nb_3_76 h1 h2)
theorem nj_3_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_76 (fun _ h1 h2 => treeBlockF_at nb_3_77 h1 h2)
theorem nj_3_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_77 (fun _ h1 h2 => treeBlockF_at nb_3_78 h1 h2)
theorem nj_3_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_78 (fun _ h1 h2 => treeBlockF_at nb_3_79 h1 h2)
theorem nj_3_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_79 (fun _ h1 h2 => treeBlockF_at nb_3_80 h1 h2)
theorem nj_3_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_80 (fun _ h1 h2 => treeBlockF_at nb_3_81 h1 h2)
theorem nj_3_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_81 (fun _ h1 h2 => treeBlockF_at nb_3_82 h1 h2)
theorem nj_3_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_82 (fun _ h1 h2 => treeBlockF_at nb_3_83 h1 h2)
theorem nj_3_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_83 (fun _ h1 h2 => treeBlockF_at nb_3_84 h1 h2)
theorem nj_3_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_84 (fun _ h1 h2 => treeBlockF_at nb_3_85 h1 h2)
theorem nj_3_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_85 (fun _ h1 h2 => treeBlockF_at nb_3_86 h1 h2)
theorem nj_3_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_86 (fun _ h1 h2 => treeBlockF_at nb_3_87 h1 h2)
theorem nj_3_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_87 (fun _ h1 h2 => treeBlockF_at nb_3_88 h1 h2)
theorem nj_3_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_88 (fun _ h1 h2 => treeBlockF_at nb_3_89 h1 h2)
theorem nj_3_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_89 (fun _ h1 h2 => treeBlockF_at nb_3_90 h1 h2)
theorem nj_3_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_90 (fun _ h1 h2 => treeBlockF_at nb_3_91 h1 h2)
theorem nj_3_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_91 (fun _ h1 h2 => treeBlockF_at nb_3_92 h1 h2)
theorem nj_3_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_92 (fun _ h1 h2 => treeBlockF_at nb_3_93 h1 h2)
theorem nj_3_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_93 (fun _ h1 h2 => treeBlockF_at nb_3_94 h1 h2)
theorem nj_3_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_94 (fun _ h1 h2 => treeBlockF_at nb_3_95 h1 h2)
theorem nj_3_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_95 (fun _ h1 h2 => treeBlockF_at nb_3_96 h1 h2)
theorem nj_3_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_96 (fun _ h1 h2 => treeBlockF_at nb_3_97 h1 h2)
theorem nj_3_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_97 (fun _ h1 h2 => treeBlockF_at nb_3_98 h1 h2)
theorem nj_3_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_98 (fun _ h1 h2 => treeBlockF_at nb_3_99 h1 h2)
theorem nj_3_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_99 (fun _ h1 h2 => treeBlockF_at nb_3_100 h1 h2)
theorem nj_3_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_100 (fun _ h1 h2 => treeBlockF_at nb_3_101 h1 h2)
theorem nj_3_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_101 (fun _ h1 h2 => treeBlockF_at nb_3_102 h1 h2)
theorem nj_3_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_102 (fun _ h1 h2 => treeBlockF_at nb_3_103 h1 h2)
theorem nj_3_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_103 (fun _ h1 h2 => treeBlockF_at nb_3_104 h1 h2)
theorem nj_3_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_104 (fun _ h1 h2 => treeBlockF_at nb_3_105 h1 h2)
theorem nj_3_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_105 (fun _ h1 h2 => treeBlockF_at nb_3_106 h1 h2)
theorem nj_3_107 : ∀ i, 0 ≤ i → i < 3456 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_106 (fun _ h1 h2 => treeBlockF_at nb_3_107 h1 h2)
theorem nj_3_108 : ∀ i, 0 ≤ i → i < 3488 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_107 (fun _ h1 h2 => treeBlockF_at nb_3_108 h1 h2)
theorem nj_3_109 : ∀ i, 0 ≤ i → i < 3520 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_108 (fun _ h1 h2 => treeBlockF_at nb_3_109 h1 h2)
theorem nj_3_110 : ∀ i, 0 ≤ i → i < 3552 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_109 (fun _ h1 h2 => treeBlockF_at nb_3_110 h1 h2)
theorem nj_3_111 : ∀ i, 0 ≤ i → i < 3584 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_110 (fun _ h1 h2 => treeBlockF_at nb_3_111 h1 h2)
theorem nj_3_112 : ∀ i, 0 ≤ i → i < 3616 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_111 (fun _ h1 h2 => treeBlockF_at nb_3_112 h1 h2)
theorem nj_3_113 : ∀ i, 0 ≤ i → i < 3648 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_112 (fun _ h1 h2 => treeBlockF_at nb_3_113 h1 h2)
theorem nj_3_114 : ∀ i, 0 ≤ i → i < 3680 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_113 (fun _ h1 h2 => treeBlockF_at nb_3_114 h1 h2)
theorem nj_3_115 : ∀ i, 0 ≤ i → i < 3712 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_114 (fun _ h1 h2 => treeBlockF_at nb_3_115 h1 h2)
theorem nj_3_116 : ∀ i, 0 ≤ i → i < 3744 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_115 (fun _ h1 h2 => treeBlockF_at nb_3_116 h1 h2)
theorem nj_3_117 : ∀ i, 0 ≤ i → i < 3776 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_116 (fun _ h1 h2 => treeBlockF_at nb_3_117 h1 h2)
theorem nj_3_118 : ∀ i, 0 ≤ i → i < 3808 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_117 (fun _ h1 h2 => treeBlockF_at nb_3_118 h1 h2)
theorem nj_3_119 : ∀ i, 0 ≤ i → i < 3840 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_118 (fun _ h1 h2 => treeBlockF_at nb_3_119 h1 h2)
theorem nj_3_120 : ∀ i, 0 ≤ i → i < 3872 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_119 (fun _ h1 h2 => treeBlockF_at nb_3_120 h1 h2)
theorem nj_3_121 : ∀ i, 0 ≤ i → i < 3904 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_120 (fun _ h1 h2 => treeBlockF_at nb_3_121 h1 h2)
theorem nj_3_122 : ∀ i, 0 ≤ i → i < 3936 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_121 (fun _ h1 h2 => treeBlockF_at nb_3_122 h1 h2)
theorem nj_3_123 : ∀ i, 0 ≤ i → i < 3968 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_122 (fun _ h1 h2 => treeBlockF_at nb_3_123 h1 h2)
theorem nj_3_124 : ∀ i, 0 ≤ i → i < 4000 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_123 (fun _ h1 h2 => treeBlockF_at nb_3_124 h1 h2)
theorem nj_3_125 : ∀ i, 0 ≤ i → i < 4032 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_124 (fun _ h1 h2 => treeBlockF_at nb_3_125 h1 h2)
theorem nj_3_126 : ∀ i, 0 ≤ i → i < 4064 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_125 (fun _ h1 h2 => treeBlockF_at nb_3_126 h1 h2)
theorem nj_3_127 : ∀ i, 0 ≤ i → i < 4096 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_126 (fun _ h1 h2 => treeBlockF_at nb_3_127 h1 h2)
theorem nj_3_128 : ∀ i, 0 ≤ i → i < 4128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_127 (fun _ h1 h2 => treeBlockF_at nb_3_128 h1 h2)
theorem nj_3_129 : ∀ i, 0 ≤ i → i < 4160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_128 (fun _ h1 h2 => treeBlockF_at nb_3_129 h1 h2)
theorem nj_3_130 : ∀ i, 0 ≤ i → i < 4192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_129 (fun _ h1 h2 => treeBlockF_at nb_3_130 h1 h2)
theorem nj_3_131 : ∀ i, 0 ≤ i → i < 4224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_130 (fun _ h1 h2 => treeBlockF_at nb_3_131 h1 h2)
theorem nj_3_132 : ∀ i, 0 ≤ i → i < 4256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_131 (fun _ h1 h2 => treeBlockF_at nb_3_132 h1 h2)
theorem nj_3_133 : ∀ i, 0 ≤ i → i < 4288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_132 (fun _ h1 h2 => treeBlockF_at nb_3_133 h1 h2)
theorem nj_3_134 : ∀ i, 0 ≤ i → i < 4320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_133 (fun _ h1 h2 => treeBlockF_at nb_3_134 h1 h2)
theorem nj_3_135 : ∀ i, 0 ≤ i → i < 4352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_134 (fun _ h1 h2 => treeBlockF_at nb_3_135 h1 h2)
theorem nj_3_136 : ∀ i, 0 ≤ i → i < 4384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_135 (fun _ h1 h2 => treeBlockF_at nb_3_136 h1 h2)
theorem nj_3_137 : ∀ i, 0 ≤ i → i < 4416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_136 (fun _ h1 h2 => treeBlockF_at nb_3_137 h1 h2)
theorem nj_3_138 : ∀ i, 0 ≤ i → i < 4448 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_137 (fun _ h1 h2 => treeBlockF_at nb_3_138 h1 h2)
theorem nj_3_139 : ∀ i, 0 ≤ i → i < 4480 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_138 (fun _ h1 h2 => treeBlockF_at nb_3_139 h1 h2)
theorem nj_3_140 : ∀ i, 0 ≤ i → i < 4512 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_139 (fun _ h1 h2 => treeBlockF_at nb_3_140 h1 h2)
theorem nj_3_141 : ∀ i, 0 ≤ i → i < 4544 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_140 (fun _ h1 h2 => treeBlockF_at nb_3_141 h1 h2)
theorem nj_3_142 : ∀ i, 0 ≤ i → i < 4576 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_141 (fun _ h1 h2 => treeBlockF_at nb_3_142 h1 h2)
theorem nj_3_143 : ∀ i, 0 ≤ i → i < 4608 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_142 (fun _ h1 h2 => treeBlockF_at nb_3_143 h1 h2)
theorem nj_3_144 : ∀ i, 0 ≤ i → i < 4640 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_143 (fun _ h1 h2 => treeBlockF_at nb_3_144 h1 h2)
theorem nj_3_145 : ∀ i, 0 ≤ i → i < 4672 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_144 (fun _ h1 h2 => treeBlockF_at nb_3_145 h1 h2)
theorem nj_3_146 : ∀ i, 0 ≤ i → i < 4704 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_145 (fun _ h1 h2 => treeBlockF_at nb_3_146 h1 h2)
theorem nj_3_147 : ∀ i, 0 ≤ i → i < 4736 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_146 (fun _ h1 h2 => treeBlockF_at nb_3_147 h1 h2)
theorem nj_3_148 : ∀ i, 0 ≤ i → i < 4768 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_147 (fun _ h1 h2 => treeBlockF_at nb_3_148 h1 h2)
theorem nj_3_149 : ∀ i, 0 ≤ i → i < 4800 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_148 (fun _ h1 h2 => treeBlockF_at nb_3_149 h1 h2)
theorem nj_3_150 : ∀ i, 0 ≤ i → i < 4832 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_149 (fun _ h1 h2 => treeBlockF_at nb_3_150 h1 h2)
theorem nj_3_151 : ∀ i, 0 ≤ i → i < 4864 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_150 (fun _ h1 h2 => treeBlockF_at nb_3_151 h1 h2)
theorem nj_3_152 : ∀ i, 0 ≤ i → i < 4896 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_151 (fun _ h1 h2 => treeBlockF_at nb_3_152 h1 h2)
theorem nj_3_153 : ∀ i, 0 ≤ i → i < 4928 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_152 (fun _ h1 h2 => treeBlockF_at nb_3_153 h1 h2)
theorem nj_3_154 : ∀ i, 0 ≤ i → i < 4960 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_153 (fun _ h1 h2 => treeBlockF_at nb_3_154 h1 h2)
theorem nj_3_155 : ∀ i, 0 ≤ i → i < 4992 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_154 (fun _ h1 h2 => treeBlockF_at nb_3_155 h1 h2)
theorem nj_3_156 : ∀ i, 0 ≤ i → i < 5024 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_155 (fun _ h1 h2 => treeBlockF_at nb_3_156 h1 h2)
theorem nj_3_157 : ∀ i, 0 ≤ i → i < 5056 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_156 (fun _ h1 h2 => treeBlockF_at nb_3_157 h1 h2)
theorem nj_3_158 : ∀ i, 0 ≤ i → i < 5088 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_157 (fun _ h1 h2 => treeBlockF_at nb_3_158 h1 h2)
theorem nj_3_159 : ∀ i, 0 ≤ i → i < 5120 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_158 (fun _ h1 h2 => treeBlockF_at nb_3_159 h1 h2)
theorem nj_3_160 : ∀ i, 0 ≤ i → i < 5152 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_159 (fun _ h1 h2 => treeBlockF_at nb_3_160 h1 h2)
theorem nj_3_161 : ∀ i, 0 ≤ i → i < 5184 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_160 (fun _ h1 h2 => treeBlockF_at nb_3_161 h1 h2)
theorem nj_3_162 : ∀ i, 0 ≤ i → i < 5216 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_161 (fun _ h1 h2 => treeBlockF_at nb_3_162 h1 h2)
theorem nj_3_163 : ∀ i, 0 ≤ i → i < 5235 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_162 (fun _ h1 h2 => treeBlockF_at nb_3_163 h1 h2)
theorem nc_3 : ∀ i, 0 ≤ i → i < 5235 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5235 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := nj_3_163
theorem lb_3 : LowerBin m_3 s_3 g_3 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def g_4 : Nat := 0x111f171f115f57ff
def ep_4 : Nat := 0x4040e000000600000046a0000e0008004e00a8000e060e000a020011101210110002001110141011505400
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

def wg : List Gate := [⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [14, 6]⟩]
theorem wfits : Monotone2 ⟨wg, 15⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003506176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717088 * 2 ^ 32 + 4003506176)) (10 - 1) := by
  rw [show canon fullMask (4007717088 * 2 ^ 32 + 4003506176) = g_4 by decide]
  exact lb_4

end PEqualNP.Outside.L_meta_123264

theorem PEqualNP.Outside.L_meta_123264 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 4003506176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003506176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123264.table2_from_lowerBin (4007717088 * 2 ^ 32 + 4003506176) 10 PEqualNP.Outside.L_meta_123264.root_lb PEqualNP.Outside.L_meta_123264.wg 15 rfl PEqualNP.Outside.L_meta_123264.wfits PEqualNP.Outside.L_meta_123264.weval
