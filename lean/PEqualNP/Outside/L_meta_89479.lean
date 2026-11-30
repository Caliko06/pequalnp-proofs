import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89479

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

def m_0 : Nat := 0x2020202020202020
def s_0 : List Nat := [0x20002000200020, 0x202000002020, 0x20202020]
def g_0 : Nat := 0x2000202020
def ep_0 : Nat := 0x20200000000020000020000000002000200000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2020202020202020 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2020202020202020 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x88008800880088
def s_1 : List Nat := [0x8000800080008, 0x8800000088, 0x880088]
def g_1 : Nat := 0x800080088
def ep_1 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x88008800880088 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x88008800880088 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xa000a000a000a0
def s_2 : List Nat := [0x20002000200020, 0xa0000000a0, 0xa000a0]
def g_2 : Nat := 0x20002000a0
def ep_2 : Nat := 0x20008000000020000000800000000000000000000000000000000000000020002000000000000000000000
theorem epk_2 : ep_2 = edgePack 0xa000a000a000a0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xa000a000a000a0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xa0a00000a0a0
def s_3 : List Nat := [0x202000002020, 0xa0000000a0, 0xa0a0]
def g_3 : Nat := 0x20000020a0
def ep_3 : Nat := 0x208000000000000000000000002000000080000000000000000000000020000020000000000000000000
theorem epk_3 : ep_3 = edgePack 0xa0a00000a0a0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xa0a00000a0a0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xaa000000aa0000
def s_4 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_4 : Nat := 0x20000002a0000
def ep_4 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_4 : ep_4 = edgePack 0xaa000000aa0000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xa0a0a0a0
def s_5 : List Nat := [0x20202020, 0xa000a0, 0xa0a0]
def g_5 : Nat := 0x2020a0
def ep_5 : Nat := 0x20800000000000200080000000000000000000000000002020000000000000000000
theorem epk_5 : ep_5 = edgePack 0xa0a0a0a0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xa0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xaa00aa00000000
def s_6 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_6 : Nat := 0x2002a00000000
def ep_6 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0xaa00aa00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xaaaa0000
def s_7 : List Nat := [0x22220000, 0xa0a0000, 0xaa0000]
def g_7 : Nat := 0x22a0000
def ep_7 : Nat := 0x280000000000000208000000000000022000000000000000000000
theorem epk_7 : ep_7 = edgePack 0xaaaa0000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xaaaa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xaaaa00000000
def s_8 : List Nat := [0x222200000000, 0xa0a00000000, 0xaa00000000]
def g_8 : Nat := 0x22a00000000
def ep_8 : Nat := 0x2800000000000002080000000000000220000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0xaaaa00000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xcccc0000
def s_9 : List Nat := [0x44440000, 0xc0c0000, 0xcc0000]
def g_9 : Nat := 0x44c0000
def ep_9 : Nat := 0x480000000000000408000000000000000000000000000004400000
theorem epk_9 : ep_9 = edgePack 0xcccc0000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xcccc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xcccc00000000
def s_10 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_10 : Nat := 0x44c00000000
def ep_10 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_10 : ep_10 = edgePack 0xcccc00000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0xf0f00000
def s_11 : List Nat := [0x50500000, 0x30300000, 0xf00000]
def g_11 : Nat := 0x10700000
def ep_11 : Nat := 0x600000000000000000000000000000102000000000000010400000
theorem epk_11 : ep_11 = edgePack 0xf0f00000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xf0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0xf0f000000000
def s_12 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_12 : Nat := 0x107000000000
def ep_12 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_12 : ep_12 = edgePack 0xf0f000000000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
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

def m_13 : Nat := 0xff000000
def s_13 : List Nat := [0x55000000, 0x33000000, 0xf000000]
def g_13 : Nat := 0x17000000
def ep_13 : Nat := 0x600000000000000120000000000000014000000
theorem epk_13 : ep_13 = edgePack 0xff000000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xff000000 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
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

def m_14 : Nat := 0xff0000000000
def s_14 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_14 : Nat := 0x170000000000
def ep_14 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_14 : ep_14 = edgePack 0xff0000000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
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
def g_15 : Nat := 0x202022202222222
def ep_15 : Nat := 0x20200000000020000020000000002000200000020202000200000000000000000000000000000000000000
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

def m_16 : Nat := 0x8888888888888888
def s_16 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_16 : Nat := 0x800080088
def ep_16 : Nat := 0x8008000000008000000800000000800080088000000080008000000000000000000000000000000000000
theorem epk_16 : ep_16 = edgePack 0x8888888888888888 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xa0a0a0a0a0a0a0a0
def s_17 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_17 : Nat := 0x20002020a0
def ep_17 : Nat := 0x20208000000020000020800000002000200080000000000000000000000020002020000000000000000000
theorem epk_17 : ep_17 = edgePack 0xa0a0a0a0a0a0a0a0 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_2
  · exact lb_3
  · exact lb_5
theorem sub_17 : ∀ b ∈ bds_17, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_17_1 (Nat.sub p 32)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 43 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 43 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := nj_17_1
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x3030303030303030
def s_18 : List Nat := [0x1010101010101010, 0x30003000300030, 0x303000003030, 0x30303030]
def g_18 : Nat := 0x1010103010303030
def ep_18 : Nat := 0x20200000000020000020000000002000200000000000000000000000000000000000001010100010000000
theorem epk_18 : ep_18 = edgePack 0x3030303030303030 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0x3030303030303030 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xaa00aa00aa00aa
def s_19 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_19 : Nat := 0x2002a002a00aa
def ep_19 : Nat := 0x28008000000028000000800000000000000000000200080008000000020020002000000000000000000000
theorem epk_19 : ep_19 = edgePack 0xaa00aa00aa00aa g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_4
  · exact lb_6
theorem sub_19 : ∀ b ∈ bds_19, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_19_1 (Nat.sub p 32)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 43 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 43 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := nj_19_1
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcc00cc00cc00cc
def s_20 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_20 : Nat := 0x44004c004c00cc
def ep_20 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000044004000400000
theorem epk_20 : ep_20 = edgePack 0xcc00cc00cc00cc g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_20 : ∀ b ∈ bds_20, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccc0000cccc
def s_21 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_21 : Nat := 0x44c000004cc
def ep_21 : Nat := 0x80000000000000000000000048000000c8000004080000040000000000000000000000044000000400
theorem epk_21 : ep_21 = edgePack 0xcccc0000cccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_21 : ∀ b ∈ bds_21, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xcccc0000cccc0000
def s_22 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_22 : Nat := 0x4440000044c0000
def ep_22 : Nat := 0x8000000000000000000000040000000480000040000000408000000000000000000000444000004400000
theorem epk_22 : ep_22 = edgePack 0xcccc0000cccc0000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_22 : ∀ b ∈ bds_22, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_23 : ∀ b ∈ bds_23, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccc
def s_24 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_24 : Nat := 0x44c04cc
def ep_24 : Nat := 0x8000000000004800c8000000000408040000000000000000000000000004400400
theorem epk_24 : ep_24 = edgePack 0xcccccccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xcccccccc00000000
def s_25 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_25 : Nat := 0x444044c00000000
def ep_25 : Nat := 0x8000000000040004800000000040004080000000000000000000000000444044000000000
theorem epk_25 : ep_25 = edgePack 0xcccccccc00000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_25 : ∀ b ∈ bds_25, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff0000
def s_26 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_26 : Nat := 0x177f0000
def ep_26 : Nat := 0x680000000000000608000000000000122000000000000014400000
theorem epk_26 : ep_26 = edgePack 0xffff0000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9), (m_11, s_11, 4, g_11), (m_13, s_13, 4, g_13)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_9
  · exact lb_11
  · exact lb_13
theorem sub_26 : ∀ b ∈ bds_26, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_26_1 (Nat.sub p 32)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 43 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 43 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 43 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 43 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 43 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 43 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := nj_26_1
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff00000000
def s_27 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_27 : Nat := 0x177f00000000
def ep_27 : Nat := 0x6800000000000006080000000000001220000000000000144000000000
theorem epk_27 : ep_27 = edgePack 0xffff00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_14, s_14, 4, g_14)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_10
  · exact lb_12
  · exact lb_14
theorem sub_27 : ∀ b ∈ bds_27, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_27_1 (Nat.sub p 32)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 43 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 43 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 43 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 43 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 43 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 43 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := nj_27_1
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaaaaaaaaaa
def s_28 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_28 : Nat := 0x202022a022a22aa
def ep_28 : Nat := 0x28208000000028000020800000002800280088020202080208000002020220022022000000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaaaaaaaaaa g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 7 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x3333333333333333
def s_29 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_29 : Nat := 0x1313133313333333
def ep_29 : Nat := 0x20200000000020000020000000002000200000020202000200000000000000000000001010100010000000
theorem epk_29 : ep_29 = edgePack 0x3333333333333333 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_29 : ∀ b ∈ bds_29, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xcccccccccccccccc
def s_30 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_30 : Nat := 0x444044c044c04cc
def ep_30 : Nat := 0x80080000000080000008000400048004800c8040004080408040000000000000000000444044004400400
theorem epk_30 : ep_30 = edgePack 0xcccccccccccccccc g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_20, s_20, 5, g_20), (m_1, s_1, 4, g_1), (m_21, s_21, 5, g_21), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_25, s_25, 5, g_25)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_20
  · exact lb_1
  · exact lb_21
  · exact lb_22
  · exact lb_24
  · exact lb_25
theorem sub_30 : ∀ b ∈ bds_30, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xfbc1f607b0f6e20db83997ad96cfed895ae5b5716a2ed2f5a31b40380001 0xc5e0c5dd4550c520b56d3550b4e0b4d2a590a511a4d1a451a3d2a391a352a31095a0956393d493939354931292e2922085a0856583d683958356831282e28220b5cd45e0c5d0b5e0b5d0b4ed3490b420b411a5d2a591a552a511a3d1a35395d495939554951094a0946292e2922585d685958556851084a0846282e28220c5e0c522b5a1b561b4e1b4d1b45a3420a5e2a5a2a560a521a461a451a3ea23d295a2956193e1932392d492939254921285a2856183e1832582d6829582568210a340c5e0c521b4da34a1b461b450a5e2a5a2a560a521a4e1a4d1a3ea23d295a2956193e1932392d492939254921285a2856183e1832582d6829582568210b4f0b4b0b470b430a4f0a4b0a470a431a3f2a3b1a372a33094709463945493f493b49374933292f292e192b192729232922084f084b084a084708460843583f683b58376833282f282e182b182728232822481f481b481748130b4f3b4e0b4d3a4f3a4b3a473a430a3f0a3b0a370a33194f294b2949194729432941093f093b09370933192f292b19272923384f384b38473843083f083b083a083708360833582f682b58276823281f281e181b1817281328120b4f2b4b2b470b430a4f1a4b1a470a431a3f1a3b1a371a33094f294b294a294729460943393f393b39373933192f192e392d084f284b284a284728460843583f683b58376833182f182e182b182718231822381f381b381738130b4f2b4b2b470b430a4f1a4b1a470a431a3f1a3b1a371a33094f294b294a294729460943493f493b49374933192f192e392d084f284b284a284728460843583f683b58376833182f182e182b182718231822481f481b481748130b4f0b4b0b470b430a4f0a4b0a470a431a3f2a3b1a372a33094f094b094a094709460943393f493b39374933292f292e192b192729232922084708465845683f683b68376833282f282e182b182728232822481f381b381748130b4f5b4e0b4d5a4f5a4b5a475a430a3f0a3b0a370a33194f294b2949194729432941093f093b09370933192f292b19272923384f484b38474843083f083b083a083708360833382f482b38274823281f281e181b1817281328120b4f2b4b2b470b430a4f1a4b1a470a431a3f1a3b1a371a33094f294b294a294729460943593f593b59375933192f192e592d084f284b284a284728460843383f483b38374833182f182e182b182718231822381f481b381748130b4f2b4b2b470b430a4f1a4b1a470a431a3f1a3b1a371a33094f294b294a294729460943393f493b39374933192f192e192b192719231922084f284b284a284728460843683f683b68376833182f182e582d481f381b381748130b4fe34bc3470b430a4f2a4b1a470a431a3fb23b1a379233094f494b814a394771460943393f493b39374933392f612e192b192749235122084f684b404a584730460843583f683b58376833582f202e182b182768231022481f381b38174813001f 15 32767 6 63 11 2047 16 65535
def f_30 : Nat → Nat × Nat := unpackForestF 0x74bdd2474718eea3d18cc54a151852e148844a111842e108801f 4 10
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 15 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 15 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 15 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 15 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 15 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf0f0f0f0f0f0f0f0
def s_31 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_31 : Nat := 0x10501070107030f0
def ep_31 : Nat := 0x202080000000200000208000400060006000c0000000000000000010001020102030001050104010400000
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f0f0f0f0f0 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 7 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ff00ff00ff
def s_32 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_32 : Nat := 0x57007f007f00ff
def ep_32 : Nat := 0x28008000000028000000800000000000000000000200080008000000020020002000000054004000400000
theorem epk_32 : ep_32 = edgePack 0xff00ff00ff00ff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 7, g_19)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 7 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xff00ff00ff00ff00
def s_33 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_33 : Nat := 0x1700170017003700
def ep_33 : Nat := 0x200000000000000020000000000000000000060006000600040012001200120032001400140014000400
theorem epk_33 : ep_33 = edgePack 0xff00ff00ff00ff00 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 5, g_23)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_23
theorem sub_33 : ∀ b ∈ bds_33, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffff0000ffff
def s_34 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_34 : Nat := 0x177f000037ff
def ep_34 : Nat := 0x2080000000000000000000000068000000c8000006080000040000001220000032000000144000000400
theorem epk_34 : ep_34 = edgePack 0xffff0000ffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 7, g_27)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_27
theorem sub_34 : ∀ b ∈ bds_34, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 7 f_34) (cur_34 0) s_34 7 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 7 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffff0000ffff0000
def s_35 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_35 : Nat := 0x17570000177f0000
def ep_35 : Nat := 0x28000000000000000000000040000000680000060200000608000012020000122000001454000014400000
theorem epk_35 : ep_35 = edgePack 0xffff0000ffff0000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 7, g_26)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_26
theorem sub_35 : ∀ b ∈ bds_35, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 7 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffffffff
def s_36 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_36 : Nat := 0x177f37ff
def ep_36 : Nat := 0x208000000000006800c8000000000608040000000000122032000000000014400400
theorem epk_36 : ep_36 = edgePack 0xffffffff g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 7, g_26)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_26
theorem sub_36 : ∀ b ∈ bds_36, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 7 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffffffff00000000
def s_37 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_37 : Nat := 0x1757177f00000000
def ep_37 : Nat := 0x28000000000040006800000000060206080000000012021220000000001454144000000000
theorem epk_37 : ep_37 = edgePack 0xffffffff00000000 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 7, g_27)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_27
theorem sub_37 : ∀ b ∈ bds_37, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 7 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xf00ff00ff00ff00f
def s_38 : List Nat := [0x5005500550055005, 0x3003300330033003, 0xf000f000f000f, 0xf00f0000f00f, 0xf00ff00f]
def g_38 : Nat := 0x1007100f100f300f
def ep_38 : Nat := 0x8200000000008000020000000000000000000000000000000000010021000100030001004100010000000
theorem epk_38 : ep_38 = edgePack 0xf00ff00ff00ff00f g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_38 : KnownBin bds_38 := by intro b hb; simp [bds_38] at hb
theorem sub_38 : ∀ b ∈ bds_38, 0xf00ff00ff00ff00f &&& b.1 = b.1 := by intro b hb; simp [bds_38] at hb
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_38] at hb
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80ec03601ac1d01e8033839c0cc0e603283901c21e103081840c2061030816c6b605a06b875c0ac0d602a83540a41ad940d8001 0xe04401c02803c4900742e00d85401928802e1100541a00a02001826002c0c004c0a00885c0100a801e1300382200682c00c03800a0500189200485400304800a1100140a0031240040a800605027d2d04f25609b49413291825d1f049a320912b411e558230a504514608827c1084c80209680112a08224c1004941d09203885e06f0ba0d417019c2d03005605d0aa0741500d82901704e0290940501180802100f83e01a0740240d802c1900502e00805a00e0780080ece0b4f9ac697336d1e5b1a1caaa4f93f49725291e3b921c69a3f8b64770d08de06519c0014f7ef296f5a529e4ca3b861466f1286d884fda349db37137649266c4e4bd81495ae112754c246a5213d45825a5904a48c08e6d0118d142198503f2c407653c0dc9d01992682f2260563a409c5141188a81f0e103614205c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01802e15065e2b81702e0506a0130a6048290110a01346680d01a0340490900e21c0380608c018028402800 0x2a1a3d0921075043680153f099f03cf012b4a55951aba755936aa975248a78953446961d4a0da485d1822120e8406a282d1015760a39171c058dc1c6aa2331118868c028689c320e17828b45c582a2b0b15038944444122505110289d244c2e2415118788434 11 2047 5 31 9 511 17 131071
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1c4c0c0b2a2a092898180806b68685a584a483a312928281310101009080100 0x17c1cbc92391704858101cb89a5b052088938346aa258051f868f81c32a2544d298294434a00a411127068cc44980a3f0d1f0385c44901a470521848c434 8 255 3 7 9 511 17 131071
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83e87a1f21e03b8760e44c8188608c00800d1990ae25c0b05602a1448804f09a2302584a092124038803800 0x410d18869f544802230051f888f8442a1a3d0d3ca89e134782214052f889fd4afca37c4ebda6de92eee917013748958446bc22bb111787c9c323c151309bb03dd41ddaaa735233289ac54e424641102889c124d02a4e0d27069b94adaa36c12b588c14440a0a6949340a93834b60a4e0d280298838821a665532a916544c82a6312268898414 11 2047 5 31 9 511 17 131071
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6687337cbc58ec14ba0ce6630d80badd0cc60ae5389841a00d6612c9445a280d0601401 0x3f15490288da13164221a844580893a95270922b85434048f6511582a4d04c7a258aa15260120c84454088a6112592a4aa4494248a415060122804492248c6151c80a3f15490288d61313422198444c0891c55234922585432028f6511282a4584c7a2589215224120b844480888e1121caa43144852488c150580a228548305888152041631044 9 511 3 7 10 1023 19 524287
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8214101f84fc07a13d01e80f017413905c80e40700b705988cc06603205804c005c12e01604b005802b054849c24a10484182003 0x1824e2fc1c5e92c27021764b078085c044b92616e0c1a408028440568168542cca459050b10895c112bc9c56838ab0584e042a4160f010a60894e4c294180182c06038060b0180e6f25edd4b5b895b65296b24ed3495a491b45216823ecf475988db1d196315ac22ad7c53af0a15d13ab626d444b81c96da85ab00ad5813aa8215403aa406d460b82816d181ea20330404a0008ba0105b08940491942a39824 13 8191 6 63 10 1023 19 524287
def cc_38_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x99436030080391c0e06934192a54ca6122904824104803c9e0e23f188c06029060201001 0xe0289be113112a6d920b30a8fe08368083f010db2598a493680c5a014d8269ae0d1f4086a95cd42a982491f010578147b020f4043389e6683c79020f00432cae65154c929990512e4923b820a7028d2040142262950c429186142c42260044 9 511 3 7 10 1023 19 524287
def cc_38_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0c406182f857a0bd01e02f00721b805c00d046413105880c405c1ad05602ac1540a905480a40520290120a8c14018080000000 0x4181440824270347e1546d948701441b848320447c83c7c8447d1547c04c7b844270346d9587a944320547a048628243901c6c1347805c7785460824150401901c060280b01c6713c7405c738547304c728445c82403010031241c85c340548a25a89a568824a87a468723e852328495a839568214e819428113a7f9367f12e7e92d51125011227d85e7b05a79856790527884e7704a76846760427583e7503a748367203271826510257101e0101d 13 8191 6 63 10 1023 20 1048575
def cc_38_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8404201f86f817a0bd01e80f407221980c805442a0150090644120090008004001820a0850020210007042841010608300102002 0x8f0548e824558146b84c668248c8548c0448b82454814a225aa1a56a024e9fa429f23a9da369d15e9a95a99956991529894e9714a96946961429593e9513a94936921327112e0412d9185a8f8568e04a8d8468d03e8b0327f02a7e82951826040215181671815841447005c7e04c7a84489254889245e8246c04c6702486a5486244859245d8247a1541b814841447d048831448293845834150140601480944801304483c 13 8191 6 63 10 1023 20 1048575
def cc_38_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9cce263227ebc5e0e97434da0b4512653098419e4e26930964b0582c1606a30180a44204 0x69249e8444c13c9e0301c14833144908546d0486f8449c13c9c1449ca549b94c9b144331549a1486d058900443992c5a0146b8349815c9795457814159401a12c069280c12c6683c9415c939549314c92944538142703427044911446f85c9084c90044 9 511 3 7 10 1023 20 1048575
def cc_38_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a24a0e5012809404a0220d100860c30218108184041060030007e0bf01f02d0a6803401a00d0060208a03041020800304084001 0xb194ab1146b084aaf8460b0208b81c42810ae05cad854ad04cac8440682ca381caa034aa034a9034a88280a020a6844ab94aab146aa84aa9846a803ea7832a382aa70268b81ea6012a4854a4044a382401814e825ae7256e695ae5156e314ee2942b513da313ae0936df9358b12e42122dc85edc05dd905cd605ad4056d3855ce854cb052ca84ec904dc604cc304ac1846c0045b9844b6042b583eb503db482eb202daf02c7202aae826ac025a582405822a501ea301d9a2541c1249c94891044a10444d134a083815924 13 8191 6 63 10 1023 20 1048575
def cc_38_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8f43a1c1e06c743a0d064702ea70381c0e0703810c80389c0e070381c04a20088402001 0x2f81a5f034bd069790a2ec1a5d420bfa957e51afa255ec46bc07d770ca90155d0268c03c8604ae42e5c454b80996f0b2dc125b41c0186968172ce2a5984cb2888b9092c01a58034 9 511 4 15 9 511 19 524287
def cc_38_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xa45fa7c1f07c1f07c1f06599064190515404c5304c121390e0380e0380e025490240631806001800 0x33e106994ad2a8da412b46236843ed0065490ab3c134641e438259c173362666844cc859980932e0e6505cc98a989112cc1656824c70698e0d322a564146c78958d11b162e62854c4889880b30e1261440bc079840c3042e60454b8099650b2b2125201c 10 1023 4 15 9 511 19 524287
def cc_38_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0566b151a847deaf074ba1d0e16230180c0603013a9848a40be2e140844019088241001 0x27069b40d37cac6f554de291bb513662a6e84832089b1153282660844b40595c093681a6d034dba95b651b6a256cc46d88a9b01335e226b82cd68484e0d2c6ac55954d5a91aa510c82a6a448d18899c173262660444b38595b092920e55034aa069520d3441405434 9 511 3 7 9 511 19 524287
def cc_38_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xce06607283844c206103003782bc05d06d856817503a01a0ccc1583a6193008843639908a885402028c105041840c00114080001 0x3bc0d1dd040f11307802a3be0f1dc028ec844769203b0081d60880193c754180060f2226bd10b5a871ab432d4a1569d0a34a839a341ad09d347ca523d82cad40a55a0427d0193d8009e2544e4cc26aff1327ec98be04c1ec0b4f205676c253ae119d407cb583d750173a60a5c1044df8213fc0d148059be0b8d5854644262fe11163058e88247301a396511cf0b8ab0546f42635411190078bf0346a42a31e1317d088b082c55412374051cc098aa044638162f8091cb288d984c68c2231a0f17b068af81c54c0a2a40d17a048e4944688222f20d151028e41386842a2f0111c7068a80146802a3081114f048c28140541a2ec091c4288cf8445d41a028051c3260cf0545d0223840f14e028e003c 13 8191 6 63 10 1023 21 2097151
def cc_38_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0f40c8ad5b06b1a4a729c26198206801f14b520481113c8f0384d1340c1300b11945108c1100400 0xff9546713cea83c8081853014fe95cfe1548002852824538140c9440c944f7038f303480818f9014fb024fa83afa036f182aec826eb01ee2012f9044fd14dfc94afc146fb945f9944f684af2846f103aec036ea82ee18228001af8816f7144f793cf6930f401cf4148f4038f3034f5a50f5248f4844f382cf2820ef034f1944f0844ee814ef034f0820 10 1023 4 15 10 1023 20 1048575
def cc_38_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x94485faf87c371b0d16830980c06030180c04ea4520823c9e0e270310f46230148a01801 0x19144880d721f3508785721d1508185121b128868490da0287ac0921814485c4e21613484d162124508445321014083c131da0248304f1f913006451209034064d02072408089620a250820932062447a41101813c7a01120214a804519ef04a79c119d602c 9 511 3 7 11 2047 22 4194303
def cc_38_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8058007e17c17c07637607607037006e16e06836806806806805e55e05e05a25815804c615c1401401210a4024020001 0x120954900a447e51197090320448f4aa09c0d23b288320548e8244700b237048dd01c8d4a24684e233268b68388c42e4601522f059170246140e19c4f018260060186702e36215170098c4844034161720924c4b525a56928ad49055a452952214690c9f4844f5d326aa31324089515049a3e0bd1e05a8e42b46c14a3209d1684a8b02345610a2a06ce98358a4171d40aa2804c0d02289c0f28c0760908904154894a4448512230890112c7e4903d4150da04103944 12 4095 5 31 10 1023 21 2097151
def cc_38_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4bc8380f00d47a8340e80d0198730641b89702d0d62a82770e0163244480710e01c020c3084104200400000 0x2624b930a54980944be491da04904834970a64b6512530886683c9581a4120f2232b92a94c950a24a611251089079349401c3be092714bd3825a9bd2b4d494a6949d3424a98d234bc90a2747cb523d974ad4b4558d025b2c92996092a48486570b52905693c2749c10a43075210397501b2d40c5d404d150254680f11004a492892084c8ec2247455197029249448f42448e15246048b681471c26384091c006827034 11 2047 5 31 10 1023 21 2097151
def cc_38_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3c0f70ee0dc1b8332660cc180d4e2804c2698d0143280500a014014a280500a01402805000500000000000 0x9fc5128013c9f84c1850300a80627a05c9e41502b02c304092771549d849003014a7496a9c256a6856a98156a085367514aa5851a941459384f9c513240c4a8aa126a3c17a8d05aa2815a84052a0c13a8204da040fa2b03a9f40d96c0329f00b8ec02a9ec098200229e007a7501d9581125c1549cc52272144954150da04888c1125b144368162540449b89326d2449b04a26b1247ac092674589991426514c9905020f04c 11 2047 5 31 11 2047 22 4194303
def cc_38_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xefba0d0f40b8ee0a8aa0a06809864190240901a5681815856040d004010040100194220040000000 0x2c045eafd16abe456aed14a9f34e9e0d36ba24d9a09260e245ad4906b423dacc8d6b215aabc55aae14d4b8524d2145ab4506ac05aa8c15aa004ea0c136a003ea7c0e696032a500c64402a75c0991b01e22804a99144a4c1328c044a6c5128b054a4005299144a381229704ca541304e034a4c55292148a44512900481901128e1541380d28c1441901528b048a240f288034a1c0b286024a14070341383604d003044 10 1023 5 31 11 2047 22 4194303
def cc_38_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8442202d668341a0d06829940994c261227b389c0e069341a0c2592c1609425100641401 0x154844ac0aa57a4e2bc269540543681c5560d2b94b95c2546252256e4a2b6248ed024625a054c092b169158340a90221ae0d2a608954824a942254c8c2a526155b50aa9a4550d02a74a152044a8822006932a10500184c 9 511 3 7 10 1023 21 2097151
def cc_38_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c802401200900450e2811018804402182fc4781bc01e00e047003705b80dc06c0b505a80d015452a003481800c00600186003 0xb6828b6c2e5b4150c10496a834b541a5b052ad728d6b04ab50230640811d03846810b442e5a01502b0593b01cb2c1a5960d03005164044b38a559a51acc09565046b241f4ec0ca46054ee0264740f58e04b084b583256c14ad60455aff29d7f14da7ca2cea50a45274ed9364709711848af90bd7c05dbc82e5de16aeb0ad75055b8c2a5c014adf08d4f845b781f45a0eadd06cc3032b70175b20b6d30587702ab481359e096c604814822b140f4ea076c329161144b0422562552aa0a86d030 13 8191 6 63 10 1023 21 2097151
def cc_38_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730c8720c46a79ce70986609825185210841e3781d1741674912044510404f13844a1004001000 0xa544413834bd034bf558bf154bed48be944bcc54a1448190449e454b6c2cb4424bd034bd034bdd4abd946bd44abcc469e454bc42cbc02413834b6158b3554bb948bb54419054bb048b98449e85cb682cb40249dc1cb2c34b2c340c434b9428ba54aba146b9c4ab9846b903e9dc3291c2a780264781e238129e85cb882cb8424a401c 10 1023 4 15 9 511 20 1048575
def cc_38_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00d336903480a4051068814409634b0250328090147063031808a0c502202fc53b11d00c886012628f107803421028704206004 0x18f844c9ca6e4c52b2528d92145c80a262812b0e08d8003aa841b4a00b9c80448281ac780b0689330d0698d34ac65a36304b71724b8984ac302362a5131427189934c342261a5130f06986a34b052e6229131008987028c3012684d7b3f6b59f356ce5a958ad3a8269b9c24dcd922c2a8f7354739a23597918e6456b2d2ac6b13dcac9d6504e71d2718e136c6c9ae2c4d12c2638905ac2c2b5fe12afe09350046a0820d400dadf06b2782e71811208068ac02d7e85cbb82a5b00b30904982034c0ca260e172cd0a97e04cbb4225d8552d625966124a140a608132cb08981944bcc265cc112d4039650140c41a602512e508818014c009c5c81529706964814 13 8191 6 63 10 1023 21 2097151
def cc_38_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2602f378bc53a753895486331885405f2f87531572a350248da612c9287438188c00c00 0xc98ac632550da0b188844cbca267a8e33c46997154cec9c6744d2ab068b8344c60a262e4d337080b824c83c2664c4e3332681ab440d52665e492a604998a5cc652a6609232e48188044a8812658550d8269508344180c15c0532a2b9949544141415a090af0281a9440d4a262a0e30f06883018c7c0a6460932207590836c041554409a5103ce4812 9 511 3 7 10 1023 21 2097151
def cc_38_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8617e47a27a07a07a07a07a07627416c46c06636606416405865615605605035004e14e046411b100100084061060003 0x1381a6bc5507329070144190220061535104862824d300e09c0d0db29433146d30256aa11b510b81c02cd2c0e09c0d0db29433146d4426e9612b5008da7845d1caa6980b34b048018141381a69252b4828c32046d1c22ecc96b644adae15dd28ad6c255b5f2abae85ed702eeb613ae0095ad046a10216b20fa36075ac036658196ae0bb5605baa02c3c8156a609b5204ba70240d81169a07b4a03ba301cd10a4686510da091608440d4a266055341271a0134 12 4095 5 31 10 1023 21 2097151
def cc_38_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21d806b835c0ac0d602a05500a60ce16509280920c9024031c18c0c602283140880bd1c6e03401610b003881c00e00310180003 0x702511c004c6fe111bb84402e511bd83402ed01bca406ee4e1bea586f8941bd24c6f0911bb0446e60f1b88346da0b1b58246e6111b883409c0d0270446da0d1b58346e8511b905c6e0151b784c6dc111b603c6d40d245b4f90ad39a334d90493e3fa4b8fc91e3e2438f08fe3ba3b8e08e637a378d28ce2ba318ac53e2a94b8a051e2594388e4fe1f93d87a4ee1e1378684d6169338504be1192b82c49e0692381813e0484b81011e030438080fdff83d7fa0edfa03a7e60ddf00367b40d5d28347400cdcc02f7200adc502770c08dc101f6fc06dba8176d204db3824692071b19446ca171af04c690071b19446c4171aa81c6a0051b005c69e091a381c 13 8191 6 63 10 1023 22 4194303
def cc_38_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x98ca6511a8c445dada6c345a0c960ae52a9044a21107a31980b2511d8c46029098401201 0x7340d033499ce124e34127344d39f4b9cf254e752473690399089cb03ce501a72c11394068270341382272e513950b9c9854e48267221138d049c6a40e30a071ed238e681c58441381a09c11389289c404ce1c226f60d37b099c294ce10a27061104e06827044 9 511 3 7 10 1023 21 2097151
def cc_38_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1983305e4bc1782f05e0ac9582b05609c9382704e09c1382704648c1182304607c83e0700e018228412001 0x77c0f371069de82cef0123d0d31e6681dc14cedca076a13154089da02cecc1275e923ae481d6a38eb118754133a9089d403ce9c1a7ae8ffd4477e9a37f4919fa04ffce277e6937f2c99f924bfc8257e3927f1491f880ffc3077df837eec19f740bfb9057db027ec811f6207fb0037d5817e980989c0d04e069d2144e8c2e744133a103819b44 11 2047 5 31 10 1023 21 2097151
def cc_38_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa83502a05405a8b0160282500a0121221402800e11c0304584b0141280408610a11402044008010020040004 0x6f60d0fa69226b41e7524fbe907de29bbc145f7427744137dc07deb83af4c1b7b60cb9905dcb82ae2c1371208b8303dc081add80b6e804bd9059ec024f58167aa0904146020b44f451e7288d3cf279cd134f3098798913ca49965a44c3ca661a513c6241e3234ddd26784903c1299e0140 11 2047 5 31 10 1023 21 2097151
def cc_38_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c25294250942328862088220665635816058160509405014050122481204812048120480e40b002 0x7e4513fe089fd124fc0127ca0d3fc69da4b4dfed1cff28c7f827bfb935fd81b7e40d7f5069ee83cfc81c7480c3f0499f7a3cfac0c7d4053e5099f203cf8c167c4093f249dd0a4dfc51f6908f7ee25bf6929fb092fd2487e805bf3829f9812fc20878c069c6824 10 1023 4 15 10 1023 21 2097151
def cc_38_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xdcb70d8760d4741d0331aa691a06809c66198251905d768d916054444d01310c024c902409024009 0x20d92483e0920eb40836901d7a388300d211358842d421034883cd020e248834511d58448320f20b830750111d38348260d1d48448200d1d483482a5720a1548245320894474c1120781881c0507d348744d01ee0447b20d1ec0347ae510900448160f205034166d72038407a60d02083480e551ed9447441302684480ad71ee8447ec0d201b4e804d3600a397368c5bd13d8004d5ee8367fc0d5fa834 10 1023 4 15 10 1023 22 4194303
def cc_38_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02e2aceb0a4a90a4290a0680731b16859160571584f73c0f03c0d22509024081200440c41200400 0x87c511f38448724f1fb8387cc0d20d9248760921b92447ad24d1b418569261d24187253a1914d8704fa1b13284e4aa0d12686a135bc0457c8111bd8347c60d1f103409c0d0270348665721914c8624f2181347c21121781885c0520d9248540921634885692214a407621121303484e9121294c848511d804475a1120eb48758111d782c 10 1023 4 15 10 1023 22 4194303
def cc_38_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x86104a084107e4fc1f831e5a8ac950a915029c50b2013c4744e09482804c4908c6180300600b11602c05800b 0x22f12471a0922e0188b60523424e8ce9363323e8ca8f61492d8c84aa309268c04962f9247360b62e82a8b409a2c8258b00911eb48864d021c1447741112a144772111dc03476e0d0f424c3cc0d0f535c8a897229a508a41722885076c0d1da03486e4d1d98342c00d0aa03486c9121914c3465122793c89c4d1d904489a0622601409c0d027234894d721c9447f0121f40448920e2240346f60d22334e88ad36222398528c61c93687c4d5bd03d8860ea210368820d620034 11 2047 4 15 10 1023 22 4194303
def cc_38_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0f71c9711c06f1a96739c27094a5090640631625815148d1140488200711c061108401000400000 0x15535c8fa901e383478c0d23eb548ead21472488e8901e28447de1102703409c8d23db5c8e8d31f70448f40e23c8348cad01fd8487da1120d92471a0923982c8ecd3a3ab425cc939472428e88fa32a3d8584f60e1358564b63912573a0b6388258ccd71f60347d60d2312387f40e1f503409c0d0271348cad223725c8da4a2361247f2121f48448d60a2350248c6492311248364922e0248c65323113c8bc0622d814 10 1023 4 15 10 1023 22 4194303
def cc_38_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80f10f881bc2de06d0b5078c7c21600700180098a4c025832818c24504d566023001704b805812c00e206823010c30504202004 0xdf0440d02a82c80905a00a49a144938091268511fe02449103c7e2070d8c0c0342281391481f40b04880708400c0b1014120020a940d15301220903427269c164d099811cc9623192a27a8184d64a0273d404a7a608d24c10a4881f35e03d62005cc0c0a9520132990224a603c924068f480b1cb01209c068138910019ae49104492007123c0d00182e48d45e69a8bb2bcd759f9acabe35595c6a32b4d26549a0ca825d4e04b287095651928ca024d93e48b2785749a8ac8dc15593a2a326c5364c8a549814692e28b2485124702f35d05d91c09d22c12a46824c850486c2084d7c1058581f30203a54606ca600c92901724802a3c804c7280888f80f10701a16002c23c049fe0a43f11449140492200b0320270da04d91207ca380c91e8154870261f40352180596a81a2cb2348e8698b98d123b1243c904490807120c0d18781a30d134622488f2011240814480024 13 8191 6 63 11 2047 23 8388607
def cc_38_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa005002801400962cb025032808c2440a1830423149800c005042218f087803c01e00c0c5042801400a005001060800400104002 0x3520a92f81325e8224bc02c9760483e41107d0aa0f40549700992dc1124302a4b40100a00892d04903182a51334fa24697444d1e851a1d0724fa0c49741491e80121cff23f9fc4773dc8de78119cef14f9dc2973b452a760a3ce51469c82873844fe6e09dcdb1379b42673644be6c095cd512799c24722c11e6682348504599407f31c0ee6301bcc403398605f3080ae5f813cba02397203f2d806e5a80bcb30134f28a92c4522580a22c104492c2a8a9c1115581a27935c51c0612b08d25589a4aa03892a2a888c110d892a4a724c94c4892944a2520921eb024944289284120d8a2823d058 13 8191 6 63 11 2047 23 8388607
def cc_38_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b09d2709c2709c270986429024090240902407993b4851138ce0380b3284a01cc70148410c403 0x27015c9be5526f0189ba0500b8449ae0f26b0309a8572699549a4532689449a00626781468ed386d34d8cc8e63a2318644f61f1357440f5d083a7ec0d9ff0357ea0d18a944914112661389964d2448545d81526482c9900926283051c552629445161511e954474152440443dc5126093c9804c243854 10 1023 4 15 10 1023 22 4194303
def cc_38_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c2709c2709c2709c2168421084210842106d9835c53444910441103c8e1380590c8210800200000 0x13f51627e2284fb14c9f42813e41327c0204f625c9ea4a93d04a2798924f20289e2048d20511d102a3a30449d64a8d2051a758a2ba10467f808b3ac521ff0224e91247de048f900d2759a734934d9d44733a08c67389ece61357ec06cfc40d5fa81a34912c80a0280cc1127181c4e2034 10 1023 4 15 11 2047 23 8388607
def cc_38_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4151068033c19624a0638710341220010007433611a04c82640320160cb005411a40d006021c50e005082801400a0050000a000 0x520080a6c0c0cb8144880440322894704f28d8984870543740600dc0624302a0720201240200e00b0628120da01ca504b549c95a920af52315d9162ad234556428aa34a15262429cc14529560a329a1424ae27c9284e8f609b1cd13224625c4244a85a893091122a440ad2341568f8272ef04aa3c08ca3410a8e81f23c03aa3406c6b00ca8c8170f602aa3004c19c08a8b80f34a01da2a291450512370224ea1548cc0a9440d028711a50e3449d228906c111c6822510454a1e4714348d2740aa50c138a162691d01523d81a37b0449ce2a9424522840a24320548660893985121f02250424ca064894084a28089244a024 13 8191 6 63 11 2047 23 8388607
def cc_38_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41d70ea07482a405202901480924c60e2051007c33b0dd80ec07603a05d00e8064410887823421a00d005062020c10504202004 0x394546bc288e88151af0aa365144742088d9cd72488223f6034a66290ff81129d1a753934da70472cb88c50409ed3713592206d2680d5fa81a35e1541c02892401129992a03915c0dc29a36c528330a3533145a4c095240119af22a07335c91e0694b84906d9a6866345a5e4734b48c69609ed2b135a4a07523c0da8ba2f35c45da966b3520d45601a6d47349a8868ace4d06a112ed4125544449b5009269f922a6a241a7c2bb4f456a9e0ab53b155a6c2a83785369a8a5534149a642914c451a980a2d2a14426428349016a9182cc8e0566b80a323811a91022ccd0447f82a8fc45124d022526148a4a288d88111a38aa360054934288d1c1201a8a248a044a422714804d24482a285038 13 8191 6 63 11 2047 23 8388607
def cc_38_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80dc02d835c4ae05702b815c0a234e0e701341980cc026012c19604128cd05c2281930468c3011800b044842010820208082001 0x55d034aba06957c52aaf0a34d004aab808d568172ac82a55804caae0895400b00600e018120216050250081b881a1dd02802804155052aa98a355213eaa22655404aaa789354e04a6e008c42c064f8808dc125ab804ad6f093add92156a23dacc4756dc8dada91adb115eb602bb6a8572d20ad5a2156b422ab65c552c80a958f14eb1829b624532c18a5580146afa28b5cc512b60a156b13ead427b5a44bab3096cce05a6d20ac4280a44981092401dac2035580066ad80c556016aaa02b53405005808d2f1548cc0a9518d12970a241b04471a0895151513d1aa54a234a5a2a95244d23a02a538154a8c4689e9142a29a037b0443388a94b0552a18a2432054a562890f8110ce12e537144 13 8191 6 63 11 2047 23 8388607
def cc_38_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x941f67c1e1781d1705c0701b16850a401004010040100298a0244902409015050140501400500000 0x15fd5cafcaa570532b3a5958818aae0a36b0d2bd0695e428aec1a575082be2955ed46af09f5774cab3a555d1269a22536a1188603225411ae4ae571552b82995bd2cadc0c56d05001a695a154acea2003492a80295955cac8aa563532b128829c14 10 1023 4 15 9 511 21 2097151
def cc_38_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x98651942418c6308858a6018060180601804992048120354d0304842008020080200350c03000c00 0x1de0d2cf05005434b36103710d2d029567d46b3a9f59c4cab425566926b32255981188683225811b2cae595532ca28964d2cb240c591052c72b963554b0ca2563062ac028db434b16a558a51a69094db046b10ae587552c328961418b080a582502bc27960530 10 1023 4 15 9 511 21 2097151
def cc_38_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd7736b94c860ac93d9c4c6613094bdd9ac860b0180b94e26130984c260ea701f8381001 0x77834af41259e512bca696f8443ba0a59d552bc2896fd34b7a1c552052ce2a960544b04925510500a8695d824b36a25754d2dc88805014b34aa574512dd2796e030a9e0a5b64f2d60896b954b68a40665126a0b0dbc54b66245b2112d4aa96394cafea2565062ad0296b034b581a5af52ad728d6b44ab56235a9552d429969d44b4c0c5a5050332a968d48b3ea24d0161b80a934c486dc22596572c6a995f944ad096564062ac828dc434 9 511 3 7 9 511 21 2097151
def cc_38_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05f02f81781b425906b07580a814f16703341980c90e4031c18c0c60220508284041060810018004001d0cb4d1b0071800e000 0x1bb9386fa92aeea46bb812aed846b8a0b2e793cbb21506683c27a0705c0142784b05b924bae172eb054172092e68447840d0a9034ba4512e38442a2052e3044b8a1100b844b9a0e1e103427a070a6814b94090a9034b920eae4036b8e0aae3026b8a07adc812ba852ae9946ba24eae8136b9e4badc122b9c1366b04ab9811ae5845b881109e01d29805700b5ec00d6afdb56bf0d4afa34ebe6d2af6b46bd8d0af023ead28f6f595abd055af214abc451af093ead64f6f092ebc04a6db922b6a4866a85a6ea15aef83ebbc0f6ed03c1d40e466035bb00caea831b860c09d81d16c056d1954b16532be144b68492af818aa8052d714cb3e512c513caf64d1ba044abc062a9814 13 8191 6 63 10 1023 22 4194303
def cc_38_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x9cce2630d84421d8e870b81a4d068341a0d0682b5429248224ca592c1446830110481201 0x6f208805c112ff9ae5fe350bfa0b97f0141bc0220db128bd42497e80a2fc8125f7044bec0717d40d2f922c5f1450be02997bc132f70205e3124bb80797500c1bb80e5ea250bd2490dd8112ed8165d3020ba4040544082f38aa5e613cba2061794052f19205d002000627973c0c00189e01623c 9 511 3 7 11 2047 23 8388607
def cc_38_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608607c57c07a17a07437407406e36e06c16c06636606606606605c55c05c05824c64a14a013c101100100084004000 0x2c99480cc511c0054c3c1230e844c3695033154c32521bf844b684b30b818c2c0530a044ade4e309838c240d30815cc1e552c112cc1c0630681419a0f00b030b2c572d4954ae0532c31440180605381401a0b31325ac4a95b1124ac4291b1023ec3e8f6f0235acc8cb0e15ec3456b0c156c2a54b0894ec1852b05946c1450b04936bc04d70412eacc4b66c05a6fc1589f02d1740949501dc0e06703015034045bd844c08511bd054c0612301044bd25506d9206fa0b26b020 12 4095 5 31 10 1023 22 4194303
def cc_38_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a0740e81d0352ea0d41a8350605c01802f0de0ac9582a0d029c33826095c204308600c00c610410801 0x31e22c63b450be02998e81331c82063725cc6c4a978c4931a814634024c62069810573180a662f1447060898b4112f809a62c038bcc2483384b32312f64525ac884ad8fc94b1f12763d24ac7048d8cc90b0411f56a23dc642b58b855b158a762a142c4027587c4e6f089b56a131bc224d8244966c82d3820561a005b8a40a7140128e402121c03225c0470c92a593124c36290e04113120aa56f124c460296fc532dd0925b6134 11 2047 5 31 11 2047 23 8388607
def cc_38_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f83f07e0fc1d17816e1dc1b83706c1cc7983305e4bc1782c1d61ac07f0f01c120c400518a014028050005 0x32f13ccba4d32e12ccb60632d0140640e06b8340065132a044b044c32a83cca60c32895cca05501501815e05327254006493268240560b33625acd695b2ba4dc9892b34a46cce9171523eb768cb3195ecc256b2f956cb254b2c14ecae5372b13ec144eb29136ad84cb2792ec984b66d05a70c1589f82d1780949601dc960672501504004718844c605506d948c08511c2854c90123238441b65631794470811321a4cc84912f5124c820a320024 11 2047 5 31 10 1023 22 4194303
def cc_38_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0de03b0f60e83d03a0721e0399730641c05786e0dc043c800d19622c0504a01212404809008510018430003 0x34112e681254b0c48978c4934001467f024b0c680e341133c01238c044cf46a19e4d233b9a06762507160899d01100192667302800629836051344a2f68845ad0e8ada1114b389a764f34dd0649b8f4926f6922e7e241cfa47b9f08d73d8ad675156ce429d9605373909f671139cd226599c4c7108955e21269b60b4e2815b380268ee0491a408b9bc1048780c899011cda489980553330926621487120899a8533340a66661480cc288e2015332824664044cc44a8198553300a4387044 11 2047 5 31 11 2047 23 8388607
def cc_38_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04a0e501280920c9024031048804402008f437a03c05d82ec06250d906803401a00a0c3861c00e0060400c0000000000000000 0x34f95cd3c55057814d320d34c834d3652b4d1469bc12b4c046d2c1734a854c9a0b01501c06848088828138081ca0340600a34914ad2251b4813ec9a4cb1192abca49b4784a7261188881963c04761a5ad8495b5fa4ed7c93738a45c9890b1123abc88db5d95ed745775a15cd6256b57956d5c55753954d4854b51946ce25175113ec184eb50936b064cb5012ec984b66e05a720158880291360849701dd3a06b4e019d2e0634a016d260574701405204746144d1612345044cf25506d93071e1533c044cee5506d938cf44d1c7054d0c0e342834 13 8191 6 63 10 1023 22 4194303
def cc_38_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8720c46a79ce70986609825185210841e3781774d13048511405003c45a14050050100040000000 0x6685135b089ae154cb8a4066512700b0e4854d7a246bc113282a9a7c18d2c0a6b60d35b069ae54ad70a36b712b5a88d94154d660c6b2050332a9ac148d58a24de161c98a937c487222265157327259a7818d2a0a3940d018869aac287281a6ad52b5628daa93ec9c996244aaf3a4daa44ad50231120644e8239455cccc966a6063528295bd28 10 1023 4 15 9 511 21 2097151
def cc_38_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0e117003743ba05b0ab0b541a80d3069814429e14f027033809033b35d02e807403a01d00e80720b3188c43441028704206004 0x1cd044d189736f2447321136b028d8c0933a024ce64d36e0541ae0d0a101c180050a092c17e4936d05cdb215060824da8111e78340661136a03879e0d0a101c59005368824da00eb67836d820ab3a026c5a07adf012dae52b6b146d804eb39936c584bade922daa1367184ada611b69045d9c110a081d58e0541923c7344d36524a73c91b6493dd904d76384ad8c11b7735edd6d6b75356dcad4b5034ecaed377224ddc4916fa23ddc28e770235c668c76f95adba55b5f94ad7c52739146cae50739136d464d71592eb7848a7085a7301586b03ddb60eb6c039d9a0e366036d960d7628341d80c4a001d17c05758254cb84934d828d240935c14cd58511cb844d34063488140620d355944d8211018014d5455335134d800e348014 13 8191 6 63 10 1023 22 4194303
def cc_38_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e48a28a08a08818047a37a07a07a07817806c637b3603602e42c12c02631e41e01c11c01c01060c20c0082061041002 0x33146dfe515a484a74211b7d92c16805027034df652b7d1461b412832046dec1737a82c06e07027034dec5377a94ade851b799451b412832046e0c9778025ae1495b84255e0e57b8315de0a53b5214ae0851b2c942e064fb0a93ae044dac8132e024bb8012ddfc4b27205a7401589901ddfa06b7e019df20637c016dee0577901406c0446d948d1851378048dde1101984473a15376838dd80d06d958dbc5127185873c151ce044dd28e374234cf44d1cd854dce0e373034ae0d1364844dc650364034ae0932f814cdae0e363834 12 4095 5 31 10 1023 22 4194303
def cc_38_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00df26f03741ba05c06d836c0b40d90690f3c39c0cd064891838a0c1108e04401a20d0050618408104002001000800304006000 0x38f834e52d6394350e4ed2392b40e46923909447561139003ce3c0c1d50447520d38d03474e1138b83474e0d38e15ce365538c94ce30511d3044e2c0638a814272d31af3409280d1eb0347aa0d1ea1441ea1138903ce220d06235ce1c101e98340820d387154926511af04c0b2113c934ff18d3b7f34df1293fc324bf0a91fc1a43efe8ffbf23beee8e7bb237ee08cfaf231eba53fae14beae51fa9143e9c4ffa313de884efa1937e764d79a133e5e4bf9512be3a49f8a123e2613f8804be1e11f86843a780fe9b03da4e0ee7283a9300ddf00369240d5d28346c80cd9682f60c0ad5782753808d2d01f49606d0281739c04f8595c7481137d018de80538495cdfe4b3798140cc511d10540e41206f8440065537b014dfe95001924df60637a814 13 8191 6 63 10 1023 22 4194303
def cc_38_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82d1b421c805f1785d1705b151d4050140488e4380e0344d02508118851140320c0210801100400 0xe7c4930db49b3ed0799249e82907a014ee725379f93ee7a4cb9712ae4249b9e04d40c115f28444120d1f18347c40d02703409c0d39d15ce725339c13ce6e4d1f0844e6c0639a814e4449398824e66d2399248e60901d8844e5a0d397244e5853395944760111d7844e48d21d704475a0b391124e4c09392340e44901d6a38 10 1023 4 15 10 1023 22 4194303
def cc_38_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xe3b44c8b11c06f1b86869c652906316e1b0685914d9304c13048520481201ec70148230800200000 0xede93bb724deda8fbb623de604b7b592aed049bb3925ecc4919702dec80abb0826ec0097af824c36d239cb40e7e511e2044c5e511e18447820d1e00346ee931e1034bd2d73ada5ceb4943ac85ceb0141df83477a0d39f1347780d2ae8346e20d39ea44e72532cf944eac4f3aa934776113aa018ea60502703409c8d3a8b5ce80512738487d0113a8038e9e0d104834e9ad3ba634de968e798231e804dba29354100f7a503ae920dba4035e8e0d3a29447ce113a013c9cc0e1f3034e44493a1024 10 1023 4 15 10 1023 22 4194303
def cc_38_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xaceb0ac292a4281a01cc689a06456354541320c02c4b028482200801104010040088200800200000 0xed8d02750487da1139112454c093bd02cefad3bbe342d5893b31242ef68fbb623de664f791935e644b7bc9256600b7bc025edad71f60347d60d3b4a389d20e1f503409c0d027134ed8d23baa5cee84a3b99249d0121f4844ee40a3b8824ed4493b4924e44493b1824ed4533b493ceca063b1014eca49153024ec6063b1014 10 1023 4 15 10 1023 22 4194303
def cc_38_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xca365032818c2c216006f836c4b40d906b06aeb5212901402a004e0a700f907813a09718b025412220e0c6822050e08604282005 0x16a4953d11267a1244bd4249e800a3cf81279d148f380896a51430d8ac04e03409c46800cd71ee822799038f3006800c570700aa0c31240d00a8314093cb22f70145df546bbbacd67439aafa9351f50693e90d07d192ee45259bf64abe78947cd926f9a245f2e2bdc1c577cb8a779214af2c293e30523850a1708141dba27db084eb3a89b66b132c5c25d8944aaf40935c0122f2a0ba3d81646e02af94051a7609b3b0129f98234970457b408850c0748980c8c201513c0233ac121f9022791024f1e0581985386d8a6f9013ecc426586c4abc709313901df1a02ba640d1ca11a77b34cd58689df4921e802278b038f14068f3c0d1cd09a6de24479c089e200a3c381267935cf08480f340d1e601a784354ef8691988923bd9203cb0447e00881380d02711a78235cef6698fb8113c081c780034 13 8191 6 63 11 2047 23 8388607
def cc_38_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04b0a5032418c1c6023011808c041160030007823c01d04e416e10ea4700380142070c2841400a005001060020000000000000 0x61b254c322a9e3c112e682278e154f78079eec0c2d18aa7b914cf70289edc063db00a1381442724a84d0553da0a67b3144f1a2a9ebc0402d8227af1240ca0a9fb0d3ff59a5fea347fc6687f8093fef925fde247fb2487f608ffeb91dfd0237f92467e4851fe40a378c145f8a27ff084efe089bfbf133f7c25fef44afdd093fb5123a7a09f4a012e768254990477e808cd9810d9901fb0803b56406ea740cd2e817a4c02b41604e74008fd900ffb101bf6002feb804f2822a68c144f58091eac1133b0a267a1347be0a9940d73310987a7234f4c271e940d3020a23de054 13 8191 6 63 11 2047 23 8388607
def cc_38_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0a80a0280a02358c2308c2308c2308c230759d0741d0741d07417632cb1284731c07010c310c003 0x3a28a23f7044fba499f70913a88927db028fb4049f59163eaa287d414cfa6281f48133e88207cf25cf9c4a9f344a3e60927cb028f94049bfcd386d9a6f6d239ef6463ce44f7a289ab5e03d690074fd80da4d01abf5034da8089e44113c80aa7c7038f8c069ac0553e200c7c3014f80261988953e0122660154 10 1023 4 15 11 2047 23 8388607
def cc_38_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40570ea854c2a40d1066892c2940c906403104821c005e866643201900b0650226092049004801e18f007021880c0050400a000 0x3858a27ff048ffc089bfc953848aa6ff1487fc0880cc113c8822790154cb8271fe80e3fc81a666140cda26164c4a3c7822017044f1c2a96d04c3fa81e7f40301b62580dc0605a00a03802cf1a4a81cc480500107fd25eff84bbe4895bcb12af8c254e004a5b7c93b6192567b246cd84858c88fb1311d5eb236b82465fec55bcb0aaff814ed62295fdc51b308a17f613ec34275fcc4dad20997f212ee0025b3b8169fe82b14402d2280523180944f81093501dfe2033fc005433808f75144fdc091fb4113b68aa3fb054fd2681f9c8d3f39a27221447f4088a98113f4a2a7e8238fcc469dec553c109a3f9054fca071f900d104822739154e74288fe0153f10247e1044 13 8191 6 63 11 2047 23 8388607
def cc_38_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03e01f00ec35292805343980c61a283140880c20a082f447613a05c82d836812e19586ac05602b01502a805402220044000 0x81d23d81c23581b14a4141467ca04a71504683d34d83a34a86634686434585f25e85e25d85825c85225a85125685025584825484025283f24e83d24d83c23e83a23d7c915a71415663312d83712a83612983412883112683012582c12456c1214f005a40d05625e02d82702a82602982402881f02681e02581a02416c02176d1548060548133447221448050442a604481245465135481723477b15480405481603440105481323465145081234020904459645473915480305481004474514480204459625c4000447991443a20540df04449c15403905c7ff14a79914606c04d0da04a06404649c0453a245407234c7980348051240da34a06434680624980424180314d8021457fe04a7980467f245e70645d81835981535168934d8143498113456e534180f25d80e25560124d80d24980c24563f2417fd15a7fc1597971567061517971467fb1457c814453e05d4ef05a40405649b0553ff0540de04d80b04a80a0498090488080468070458010440f2041 13 8191 6 63 11 2047 24 16777215
def cc_38_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xb05128140994c2610d84405c8e0702d960b0582c10c8040201005d2c1446830180c06006 0x83e4a80069120bc9240e82483b4a80068d20e52e41c2545e32490520a2084122080347cd29506a5193d0252078468332b90645520bca62b792c8280310400520bd1ec1723582d294e365193cc2520704682b4b90549520a4944141241da048e2e0d1f2ca538b1464f209504a11a08cae41115481d2982da4b20840c410014 9 511 3 7 10 1023 23 8388607
def cc_38_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xad6b0a86a0a82919525094250942508158845d104411040500400f11e0701c0701c0701c07001c00 0x8574a90724a20cc924158288230490b40d21681a42e94a85c28d0b612a1642342ba548562510aa492150144298247cd2b0e36551f38a438c1444f20b08281513d4242088448474b907c9320ed1e41c1288322490540a20881242503484a06907c8f60ed1d427a3684e46b09a52a130a342584a84908d08e97211926422a3c84425108649210814420824 10 1023 4 15 10 1023 23 8388607
def cc_38_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xc206102e0b682b20d31a9814c0a60530270b3809c04a125012809404a0228b0c2840bc188584001c10e005082801208900402008 0x87e45887d4505f014c87504c86d0406e324c5861444180347d314a87a1466e313d5771354fa04a41704687845887745018534c87604c87504042234a8723467d204a72004687045886f45086e14c86d14020f04c33714c18904471f0347d114a71e1464f804a86a04633703d1770358b145e8b045a8ae4598a84588a345689e45289c45189145088f35a88d35688534e83c34d88a25a88725688624e83f24d88623e8852398662328642317d015a71d15688214e88114d87f14c60c1495ed14587c14287b1418791406e213d67c1354f705a41605687404e87304d87104c22d04920e04586c04286b04186904033603d2b303584f25486724c84e25486524c82e12481c02441304471a0447cf1587191548631488621444f6058412054861048860044 13 8191 6 63 11 2047 24 16777215
def cc_38_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb2e0a5681a0253942508ca308c2308499864154541324c130448f23c0b428491240901144010004 0x89045888e34488c2588892347d51587251548a21388a11344fc05841e0548a003889f03489d35c88315c87d15087705c86f05089a23489a24489712489402489712489302489412489302489034d89b34588c23a89923689813a89613689503a89203689045088b25872315441c05488e35088824488c45088b35872214441b04488935088824472114441a04400324c00324c88445888345058234c87604c86e04072934a8803464fb04a419046 10 1023 4 15 11 2047 24 16777215
def cc_38_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f07c1780f01e03b0f227f4f81f03e07c0d152424034a604c01802c2580720e01c03807004508008410001 0x8be0448bf02c8bd0208b91448ba12c8b81208d235a8d13568d034e8cf34d88534583a3428ca25e8c925a8c82568c32528c22468852458c123e83a23d7d715a72a15663d12d8c01298bc1255831214fe05a42305626802d8bb0298b70251860218af45c8b51488b41448b30488b20447d615872715472913c7d31304fd05842005442203c4f80308af35c88415c87e15087805c8700508ab03c8ab03c8ad13e8ac1328aa03e8a903289d45c8a715c8a61508a505c8a405041f044726044 11 2047 5 31 11 2047 24 16777215
def cc_38_70 : Nat → List (Nat × Nat) := unpackCursorV4 0x9209209208858808808808808807e57e043e4013c23a13813803613603412672602222202202202201850c6006000000 0x8df15c8de15457014c8dd0188dc0148d905c8d805417004c8d702c8d60248ed45a8ec4568e735e8e635a8e53568e03528c134e83d34d8d024a8cf24988624683d2418862368c22357d815a72f1566e414d67d1455f413d8db1398da13560a1314ff05a42805633804d2b404521503d8d50398d403522b03184523472e14442704486723486524442604472d04484524872c1548ce1488cd1444250548cc0488cb04472b14442404488e2448c71288c61248c50288c402489d4588af4505f014c58214020f04c18504084725c85725456f1285e312416d0281da024 12 4095 5 31 11 2047 24 16777215
def cc_38_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204c1660120490048024012008434202101080820c102080e48273100c80040020010008002c51210900480201100070400e000 0x90124c9002448ff1288fe1241eb0247db14a7361460da04a0640468f115c8fa14c8f914419712c8f80188f70148f32348f43498f23418f124d8f02450da14a0641467da04a73504692745992545191f35d91135a92335692135592025e91f25d91e24e91d24d91c24c8c324a91a24691924591424484024291323e91123d7d915a73415663f12d90e12a90d12990c12890912690812590212459012150005a42d05626a02d8fd02a8fc0298fb0288f60268f50258ef02419602184634473315442c0548463488eb1488ea1448e90488e804473215442b05442a0447310448892347301548e41388e31344290548e20388e1034 13 8191 6 63 11 2047 24 16777215
def cc_38_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0335bd2e1ace4790240902406a9a068182601804d5303d0f03c0962409024081200800200000000 0x88e24491012890b1249010288fa0247dd14a73814650404a43104689a2348af45091835891b35091725c84624c91223c90f12890a1249000288f902491834989b34191724d91224a9162469152457dc14a73714650304a43004691224400323491024c90f2445ea1248ff0288f80240db14a06614650204a42f04690415c90b14c90a14459312c8fe0188f701490623490734990534190424d9032450db14a06614650104a42e046 10 1023 4 15 11 2047 24 16777215
def cc_38_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205902c03600ae0cf227813c09e04c0e5051c38c0c506281140841c1060810407c19c88e006042a190148003821c00a1020c004 0x43b04474204485735488923474115493d13893c13443a05493b03893a03493845c93714493604485745088823400335c74014443904400325c4350445a915493001892f01473c1441b105492c02c92b02493245e91345d93e35d8e63598a335593935193534d93434593325e92025d93324e9322499232429212418d123a88723693115d61a1595fb15592e15180e14d7de14a74314679a14573b14492d05d23c05921c05592a05154104d50504a43c04649f0454340449182549282449071248f402489a2449061248f302492634491b2548af2449051248f202492425c91623492225c9152449031248f00247391545b41486041444320541ba0482230440032549172449041248f1024 13 8191 6 63 11 2047 24 16777215
def cc_38_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60f617a05b86da0eb0b30b941bc3b6a1a04d006413105802b825a0ad01680b405a0281510c8804402104f847c03e01e04e0401c 0x37b04474a15495f14895e1444320542230444a115419c05c7e214a7501461b504d0da04a0640464a104520904420934437b2444324541ba34c74905495a0389590347481540da34a06434681004d7e104a74f04679c04574704494845e91f45d96935d9683558b134d9673499663458e034195125a95025993325691f25193324694f24580f15d7e015a74e15679b15574615460114d96514a96414996314896214696114596014461514154205d50705a4470564a005543f05422204d95d04a95c04995b04895804695704595604423604188b35489d24495334493824492424492225474514443e04484523889d45894d14c94c14094b04c94a04084624c88e2445931285ea1241970281eb02401704494602c94502001914494212c94112095445995245195135e95035d9323559113528d234a88a34694f25693225594e24e8c924a94924685224294823e91123d7df15a74415664512d9471299441255a412150605a43d05627002d9430299400251ac021 13 8191 6 63 11 2047 24 16777215
def cc_38_75 : Nat → List (Nat × Nat) := unpackCursorV4 0x8309f077b05d077401c827201c416a1da0262198415f097815c09547540534721b084021007831d046831a00545130834608141c1001c000 0x72214445b04477b35465c23c97f12897e12445a0549770289700244590540db24a06624654904d50b04a46a0464ab04545804476514441b04438d04497a2389792347641549781389771344740542ab0344aa15427a05c7e514a7721462f504d0da04a0640464aa04576304441b1447620442a60442a624438d14447435428523c9731289721247610549710289700247601540da24a06424681604d7e404a7710467a504575f04499345d99145a99945699745599635e99335d99234e99134d9522599252518e023d99023a98f23998e23898d23698c23598523484023181515d7e315a7701567a415575e1546e513d98213a98113998013897d13697c13597b13465913154805d50a05a4690564a905545705433903d97603a97503997403896f03696e03596d03428403184745496b14496a04492845c84735c74b15444405473915460414444305495f04895a04479d25459615c5af14d0db14a06614679d14550904a4490467394545b434c44205495e0389590344410540db34a06634654304d50804a4480464a2045440044 14 16383 6 63 11 2047 24 16777215
def cc_38_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0e62e60afcae0a64a60a229a49819618e48a28247477406c45a95055005004c24824424402502402021270e2026001 0x99f15899e1549aa45e99245d9ab35e99635d9ab34e9aa3499993429973419a925d8c92598a32559a425196824d9342458ec23d88d2359a115d6b11596871559a01517ea14a77614699d05d2ef0592be05599c05151104a46f04699a35c9872347e914851004899835c98623466614868c1442900482c104498b12498a12400335498923499515499405476d15446605400334498823476c15446505488923476b15498413897f13446405497a0389730347e814a77414650f04a46d04698925c98824c84523c76815498312897e1244610549790289720248af35095325892625076715446005498b14498a0447691444620447e713850e03898934d98834a98734698634595324989924181714d7e614a7731467a714576614454a04d50d04a46c0464ac04545f04472214445e04498423898323477b15467a13445d0549780389710347a625465115c6b914d0db14a0661467a614550c04a46b04645c044 12 4095 5 31 11 2047 24 16777215
def cc_38_77 : Nat → List (Nat × Nat) := unpackCursorV4 0x960480e4010087e0be05f00f417a0361db00d80661b205900c805e1ae046442c11408a005002801400a0020c0c10600108080001 0x9983549bf1549be05484523888923477b15465c13867a1344740542850382ab03484624c47304477a04489d3587791549b913c9b81304720549b703c9b60306501549b40189b30144710542790549b002c9af0247781549c045e9bd45d9aa4559914529bc3569aa3559bb34e99134d9542599272518ed24d88f2458e623d9ba2399b523585223181815d7eb15a77e1567a81557771546eb13d9b21399b113566113154b05d51205a4770564ad05547005433f03d9ae0399ad03528d03100335c00335c85725488e2449a81289a71249a60289a50240330449a30589a2054035144 13 8191 6 63 11 2047 24 16777215
def cc_38_78 : Nat → List (Nat × Nat) := unpackCursorV4 0x1241920460e3010847c23e01b10d806c0330d980bc45e02f01588ac04640188002000 0x84725c68c1449cb0489c60440db14a06614651504a47a04699535c66634c9ca0389c50340db34a0663469bf24999524196b14d93714551404a4790469cb1489ca1442c10447ee14a7811460da04a06404699435c29034c9c60389c50340da34a0643469be24999424196a14d9361457ed04a7800469bb45e99345d9c035a9bd3599ab3569933519ab3469bc34596925d9352558b124d9d32499d22458c32417ec15a77f15668914d9d114a9d01499cf1489ce1469cd1459cc1446a414151305a4780562c004d9c904a9c80499c70489c40469c30459c20442e004199a344 13 8191 6 63 11 2047 24 16777215
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_78 (Nat.sub p 2496)) (cc_38_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_38_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_38_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_38_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_38_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_38_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_38_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_38_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_38_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_38_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_38_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_38_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_38_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_38_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_38_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_38_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_38_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_38_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_38_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_38_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_38_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_38_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_38_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_38_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_38_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_38_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_38_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_38_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_38_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_38_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_38_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_38_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_38_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_38_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_38_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_38_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_38_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_38_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_38_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_38_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_38_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_38_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_38_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_38_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_38_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_38_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_38_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_38_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_38_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_38_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_38_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_38_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_38_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_38_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_38_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_38_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_38_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_38_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_38_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_38_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_38_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_38_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_38_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_38_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_38_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_38_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_38_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_38_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_38_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_38_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_38_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_38_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_38_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0x9c2493384916708a54e11499c229138451a708a2ce11449ca291394512708254e10499c209138a0e27141a4e10469c208b384110005a7cd6c5e9be2a937c1526b62ecd6b569ad69d35a8e66d89e4db1309b607936c0c26b51acd98189b302935a4e66b49acd782c9af04935a0e66b41a800b4b99c69d338d266712ecd29289a524934a0a2694124ce2519a20b1344152670aecce15199e2b133c5526702ecce05100168f334d725b62b4cc35c96d8ab2dad7a650aa4ca05496d6bb2dad3a5b5a6cb6a3a96d4732da8e25b51b4b6a3598a289314112619a6cc334a98668d30cd165b51a4c1a389834692da4ea5b49ccb693897e2512fc4925b49b4b693596d2692ee8e25dd1a4bb9389772692da0ea5b41ccb68389702512e04925c0144b802496d06d2da0d65b41a000b4396a2892d4112559aecab3559566932acd16558a54ab1499562912ac51a558a2cab14495e2912bc512558254ab0499560912b20e25641a4ab04695608b2ac11000527ca0459953689281146501af4a035d9404ad28093a528a64a514094a099294102501234a023e94025328a0b2514104a01259400532824b2504904a0025001497254d764e89c49d13493a0712740d24a9a8c9b45c93628926c1124a9a6c9534592a49d2549264a8aec9781892f0292545464a82ec9582c92b04925414400523c942448ef8b324cd123be28c9225c8ef6ad2449723bdaac77a5e8ef4bb1de93a3bd26c77a4c91b6a11de91a3bd22c8ab4991549b22a91a45522c77a448ef47d2249123bd1ec87a4c90f4891de4aa3bc94c7792890a2992145123bc9347792590369320c8d240da0c81a4d90348b1de4923f92647f2448fe2511fc4923bc154778298ef0511ee5323dca247b8188f70291de09a3bc12c783498f34691e0d063c126c782458ef04800290e3522d46a4568e82911d05123a0244740448d46bd1a8d6a351ab4709388e12691c20e23841a46a3528dc2b91b85523700c46e0148d42731a84d63582e46b0548d60591ac0923501cc6a03500147f16ed6a2ddab45bb4e8b769b19652232ca24658488cb08916e97a2dd2d45ba568c4251188492310144620248b74a516e91a2dd1f45b9298bd05917c1122f41045b9258b70531704b22e4a245c1208b704a0028ee2c8a44591448b20911641121a62f434c5a8af6b90d31662a49f4549328ab0791520fa2a419434c588a42b91485422902e4520508698ad13e4e227c9a44f83889f0690d314a275ae434c5189268b1349122491b44913a8972491244da2481d4499248930491240da1a6284484508696b511cd421a5ab445c5088b6b10d296a221a84442448694ad0d28fa1a51cc41c588838a10d253a1a4a6c403468692990fb1621f6284349428692830f451a1a4a043ac588758a10ea1321d42043484e86909b0e4d1a1a426436c5886d8a10da5321b4a04348428690830d411a1a420000a37867499034d1a1952640d3458602910c05121802443004481a4bd034976164a542c9468590950b40d21642340d25c8534a90a64a214c9242982885304903496a0692b40d25584946d0928d6124a54249468490950940d21242340d2548414b90829321051e4209288412490820a21041240d25281a49d07c95206926c0d23e83b4a90348f60e12e41c25481a2550344a60d4a340d1288322b90645520689340d12582d47b05a8d60b4a540d1248284b90509520a09441412481a0550340a60942340d0288202b90405520800c41001481a04d03409606d1ec0da3581b29503409000519c00b5981646902c0d2005a8c00b49813469024d02005a2c080448014bb00295600524c00a458010950021260042440084680108b0049260149240124180229b0045160042200094f7fe090ffc111fc12f3f825d7f02acff20e1fe41a3f814e7f028cfe04f9fd01e3fa0307f026cfe04b9fc00cbf8015001296fda121fb4223d734f7ae696f5cd1df922a3f22387e7688fc88d1f901c3f20347ae686fc2121f84223d724f7ae496f5c91df69263ed2447da050fb4091eb921bd723f7ae476fa3161f46283e894c7d1280fa2131f44203d72377ca4b8f94951f28943e51247ca050f94091eb919bd71467c6070f8c0d1eb89fbe18187c3028f5c4edeb89bbe02447ae266f5c4bdeb895bdd83c7bb060f5c49ded8a63db1447b6030f6c051eb891bd994c7b3288f5c07deb80dbd70177af248f5c04c004a53d58487ab088f28d75e51a8bca3497a5468f4a4e1e941a3ca3417944baf3e931e7d223cf82879f048f28945e70a43ce04479449af28915e601c3cc03479429cf28525e502ebca05100128ee1ad3de44123c693e78f058f1a499e340ab86b4e78a070f140d1c3527bc3828787048e1a92dc3523bc235470d486f00d71e001c3c003470d47ee1a8edde1a73bc34277847cef40b1de092bbc02570d472e1a8dddc52e3b8928771248ee20a1dc412386a3375f49cebe935d7d1f3afa3d75f254ed2531da49e3af92675f24aebe491d94923af82a762030ec4051d7c133af82575f048e1a8c5c34a7b8694b7584b8eb0941d602e3ac05070d28eea64f1d4c9a3a9818753028e1a50dd3dae3a783874f068e1a4fdd1da73a3b4d747472e8e0e9d1c1b3a3835747068e1a4f5d14a238693b70d26ee84091cf120b9e14e73c27ce7c491cf09939e04d70d26ae6a571cd4a639a93c735268e6a061cd40a386933730690e60921cc41239824070d25ee56911cb41a39594c72b288e1a4adc79ac38f35071e690e4c091c79a039234071e490e44901c78a238f03c71f068e3c0c1c3493b8a95c7152a8e340d1c54a638a944717068e2a061c540a38692370d09ee220f1c441a38684b70d08ee1c551c342180094670b2b8de4959c24ae3792556f22bcde4575bc8a73791466f227cde44d9bc89737912d6ff28ade44b1bc80d3790196fa294df4519bc80c3790166f202ade6535bcca53799466f328ade4050004a1b778486ef088d8ad79bb01c3760346c56b4d8ad59b991c3732346e6070dcc0d1b15a9362a4d6e3280d8a915b151cb62a356c52b4dbc911b14ab36e0546c5074db2171b642a3628396ce294d9c519b3826b6a0386ce08cd9c115b441236783a6cf06cd9c111b141c3628366c506ad8c929b189eb631356c6094d8c119b141a00093f68e4b4d1c959b042236003868e49cd1c935af02435e04468e2bcd1c575ad4a535a9466b5094d6c0d1ad42334715c6b2030d64051a38ad35814868e2acd1c555aa0a53541466ab050d504f9aa02535404668e2a8d4a061a940a34715268e28cd1c4f9a389b34712e69e2b8d3c551a380d347019698294d30519a641a34c04668e030d2a171a542a34701668e02ad1e529a3ca334793e68f094d1c0500049db4514468a090d141119be2f337c5a66f8acd0a0e1a141a337c5266f49acfe9719fd2a33f82867f048cde9059bd1eb37a3566f2b4cecd419d9a433c024676680cec9419bcab33a044673050cde4f99bc9cb3784d66f0820024dd9b52232525a64a4accd45319292333414c64a48acc85219902433204464a2bccc4951928ad33014864a2accb44f19689a32d12c65a030cb4051928a932514e64a29ac944f994c1e32a044653060c944d9940ae32815464a25cc9a9519341232512d64a032c9405400499b23848647088c509798a12d314256640498c80911900143200246284a4c509398a12531cc586398a0c721318e4203142466344b8c689518d01431a024628484c505698c41a31794c62f288c505598b42231603862829cc505098a014b1402500125ec0c9698192b311954623028c0c9298192330323e60647ac3a1218742230315e61b4a8c0c569864a4303156616030c2c051818a930a044612070c240d1818a730695c60d2a8c1a0618340a30314a60628cc0c5098189b30312e606032c0c05400495b01144602090c0411170daf2e1b5a5fc6b8bf8d417f02e2fe0505c36acbf20a17e4122e1b525f7088bea0e17d41a2e1b4e5c3694bdd1617ba282f714c5ee098bdc10170da32e1b425c32b4bd29417a5242e19565e52a8bca4f17940a2e194a5e3480b8651970c972e19295c307cb860f576d232ed84a5db08cb860f17642a2e18325d60b8bac15170c18ae214a5c428cba45117109d2e21365c425cb881357341c2e20465c408ab940917141d2e28365c5054b8a0997140f2e20445c306000249d5352d2a6a565bd268b7c1116f41c2a6a4e54d484b704f16e4222dc03054d46cb6c4f15351aad91485b2090b64111534af2a695d5ab294b565196ac252d60345ab08ca9a571694aa2d294c5a5288b4a0616940a2a695a5a3290a9a559534aaacc14a59828cb3c0a16609f2cc13259b040b30499660252cc04654d2a8b22571644a62c8944591258b220616440a2a695254d29cb1a571634aa2a694d58a294b14519534a62c215c5842a8b085116100c2c201454d294b02501604982a694657e2b8afc551534a2aba14a57428caf40d15e4142ba13e574264aec0d15d4102ba12654d288ada5715b4aa2b694c56d258ada0615b40a2a694254d27ca9a4f5534972b3954567288a9a4b5588ae2b1154562298ac45115340d2a681955c294ab85195741a2ae04654d030aae17155c2a2ab84c557088a9a0595340aaa714a54e28ca9c4f9538992a712a54e24ca9c1295340a00092352a6b2a928d15249a29535152a692a8c8d1515a0295345543288a549754a92aa9524952a48aa545754a8ad29515652a2aaa6ed394dda6a9ba3953726aa545514a8a529514953328aa545214a8a329514552b472a5c4914ad18a9593d52b26aa5451000427a8ba5a5174aca4a521494a228b95e5172baa2e1594809c29013451709ca2e11945c1f28d93c51b260a2e0d945c1728b82651703c00212d450a428a1444b369e966d2d2cda3a85c5450b470a1cd1142d1a28593850b268966d0d420a42841444b349e96692d2cd23a80a4c501488a024a140492259a434b347e9668ed3e22c27c4504f82989f05013e02627c0404b346e9e29713c52a2789284f12489e20a13c412259a334b329e96652d2cca52599474e669c9cc8e53a4922732314e627a9cc4d52cca32599434e20709c40d12cc9fa6e95c4dd2a89ba0613740a25993b4b326e9664cd2cc97a5992b4d60789ac0c12cc93a6795c4cf2a899e53133ca22678184cf02896648d2cc232659384cb2689660fd320162640244b30769660dd314a22598334b305e9660ad3009e2601304b304e9761312ec2225d82c4bb04896608d2cc0fa5b84c4b708896606d2cc0ba5a1244b30260021292c0a425814448d6ba91ad45235a4a552344aa2689540e1235a0a46a5d4a44989489112909425212448d4a294251128424246a4d48d48a91a575234a8a4e04848d29a934511234a524694648d28a9268c524c9ea4984e49308491a51123c2224783848f06891a1392342480084736969e9140912181f24402c48604c90c058da5a72418384830686d293d200142400243694966d291d1f5aa1b4a434796b88f20e11e41a1b4a3f3694768e2d391c5a1238a3e4730588e24951c4129b4a3936946e8d49711a89423512446a0508d4090da519a2c24e45849a8b08f91611ea2c12a4622988c44f11609322c1254582488bc4911601522d81845b0288b009916012a2c0243694626d253cda4a5a28a5c4514a08a2171144281b494744c2788984d11300c226014369286890d711201c22403436927e880d39101a6a202394400748800d91001aa2003436927a87c510da49d9b493743b04886a9050d4a721a93e43724886a4c90d4269b493542e2b885c5310b89e21713442e03085c050da499a14b484294908540910a5201b492f42448884c0d1090a621214436925682ed6105da820bb4841f04882ed01075a020ba4841b48082e51105c1e20c0344170606d249d038ae20715441306881c531038a220803440e03081c050da4919b484f40a0788140d0da4259b48474072a86d210d015ae1b483f40069c800d350011ca0013536907a7fc110da41d9fab4e3f54727f4490fd5189fa93d3f526a7ea0d8fd41a1b483a36906e7c2938f851f1f7a4c3ef4787c24b4f84949f09253ea0307d4050f84909f082d3e10527c2094f88261f103c3e20587c4090f84109b48363db4827b6534f6c271ed83e3db0646d20d4f60161ec0243a647e7aa0b0f54121d323b3a646e74c8ccf451e1d313f3cf27874c4ece989b9e62443a6266794930e98979d312b3a624e78c8d0e98919d303f3a6076780900f00a61e01403a606e7780f0ef0161de0243a606674c0bce98159db94c3b728074c09cecc261d982c3b304874c08ce980f9d301b3ac490758900eb11c1d62303a602e74e130e9c221d383c3a706874c04cda41a1d09443a10b8742130e840e1b48333994b8732950e65241ce1243994807344d0e64221b482f39128872c110e442e1ca0343910a8722130e44221b482b38b690716d00e31201c614038b0886d209ce1ca21c384c3870886d208ce0ca61c19443830886d207cdfca21bf84c37f0886d206cdd92c1bb25037b0686ec930de5201bb2443772706ec110da40b9b51443730886d4170dc41a1b505436a0986d4110db41a1b503c36b0686d40d0da40980084636704868c968d942e1a32563622886c4170d18ab1b005c3462aa6bc550d182f1a305d34609c68c118d181f1a303634605c68c0b4d54231a302c34604c68c094d3c269a784634f08a68c090d180f1a582c34b04868c074d1ca51a394634708a68c070004219a1948343288616d78d009c1a013430b6b4616d58ce91c19d23433a2706744d0c2da9185a4d337080616914c2d1c985a35333268616568cb92e19724832f24865c900c2cab19615430b274652570ca4aa18593931e29a63c528c78a318f1453230486420e8c841b18f14431f08863c058c2c9c18593630b26a62ed28c5da318b92d31724a6164d0c54a2189938313268616168c312218604430f0686180a0c351a18602430b0ac0020fcc2412162a5a3070b858a958b14ad18204c30328858a558c04a21801382c529c58a534be8ac17d1542fa2905f4510b142f16285d2f32945e6518bcc2517a0342f308c58a170bc0161780242c50b45d8520bb0a21760482c50ac58a154b90a51721462e40945c8118b941417203e2c50a85c20b0b84121628522c508c58a0f8b141b16282e2da0b85b4150b141696a14a2d428c5a8128b541a16a0462c505858a098b402e1680542c504a58e528b1ca316384a2cb06858e118b1c1f1640442c702458a090b140f00083b2c1290582510b042214fc5e29f8b453f158af09c15e13429f8a453e934ad92e15b2542b625056c490a7d2094fa3d29f46a53e568ac1a415834029f2ac53e534a7ca094f85a2a46a0548d20aa4121523402a44a054a8c0a949815204429f0ac544110a841414f83e29f0720020dc9d52d13aa5629b2884ea568a64a213a9562970984ea518a542613a9452902a8520520a40a21480482750bc51c5509d42d14594428b0904ea158a141e14283428505850a090a140e13a85227509c4ea1349d41f13f13c27f2884fc4c09d41b13a82e27504c4f21709e42a13a81e2762a84ec4909d40e8008332722904e45109392f12725a24e4ac4d69309ad2213592826b24849c9489392712724a2648b04c9140990a613214024e48c4be97097d2a12f92825f24849c908938ad12d94c25b28849c5589389492712524e0b44ac0d094ca612994425308849c1589442212803824e09c49c10800417913a5a2274ac44e568924a21139562460a848c09089ca511394622727c44e4f48fcaa11f94823f28844e1788f4aa11385a23a28847412089c2b11b82c23704844e1488d4a211993823326844e1388b82e11705422e05845c09089c2511384622708444e0d889c1711382622703c0020ac88ca41119442230883a6d7874dad10eb5c21d6a043a570874a80e9b5621a25043449074da910c14421627042c4d074da70e9b4a20f8b041f14083ca610794020f0983a6d1874da110613c1d32b440c9408241a10324c20748040c91074cab0e993e1d327a402528804a30e993c1ff2a83a64c87f0ae0fe1541d32623e25347c4a50f89461f128a3ec0907d01d0fa0361f12883e41107c40b0e99301ed2783dc5107b4980e985a1e54a03ca920794220f40381e50583cc0d0794100e98561e32883b84c0784100ee0541dc0783bc0d0774100ee0141d30943b0900764220ec0201d308c3ac110754180e982e1d305200209c744120a325a1cf0b828c958518ad0e604c1cb28828c558724a20e39381c706828c538518a10e21441c22603840f05189b0e003c14626a3745606e8aa0dd1481ba2883741205182f0a305d1b32943665186cc250da0341b308c28c1706b42a0d684c1ad08835a0b06b4120a305a1a92903525106a4240a30561460aa33c528678a30cf04a19e08c3440a06781f0cf03219f04033c0985182a0cb85c19709832e11065c160cb82419703828c148518270c985c1930a828c134634a50c694618d09431c0d0634230a304c1870b830e15061c220c382c18704828c128610200c203014608c3021706042a0a30451742942e85185d0250be03417408c2f40d05e4140ba03e1740642ec0d05d4100ba0261460882da1705b42a0b684c16d0582da0905b40e0a304214607c28c0f4518170b285c1650a82ca130594220a302d15f2942be51857c250b003415f08c28c0b0518130ac85c1590a82b2130564220a302514c294298518530250aa03414c08c2a40d0544140a603e14c064298098534220a601214604828c07851c2a0a384414704828c0740041188b25a1164ac2841105041c08b24e11648422c8e84f42209e03011646c22c5784d92a09c14413629826c510458ad09a1481162ac22c548458a709795c12f2a822c528458a308b14211627c22c4e84589b09295c1252a824a530494a208b1321160b4240510480260900441160ac23a1504741208b04a11608c22c0f845c2a08b84411704822c0c80040f87125a0e24ac2229504449207124a0e248c1c48f842d2a085a4410b2481c48c8388ad0841440e22ac20c5104149c07114e0e22841c44e8404a20801300e226c1c44b83889687e1540e20bc1ee5503e42207b84c0f70881c41683d0a207a0480e20ac1c41483882707785c0ef0a81c4128388230710420e207c1c40e83881b07285c0e50a81ca130394220710320e204c1c40780040d86f9440df0881449782892d0512560da2581b40602892906b9340d7068144938350ae06a1540a24941449182892105123e0a247419a4f03341e0512360c82b8190550320a60641440a246414456830ca80619480c30a01445582fc9c0600440bf0701445382f4960511420bb2581444e82dc9805c0440b70601444d82882d0589500b12901621402c4220510560ad27015c1102b41c05104e0ab0581441082a41605103a0a526014c110294180510360a203c1440640040b8501240024b40049582712a04e1240024941341300092304c02400247c1289502512204a124002464124490008ad0481440022ac11a5502349200114a08b0980045182241200113e0852a810a51021492001132083058004498204160011250752940ea5181f4a203a93a07526c0ea4b81e0a203c1340752440ea0781d40e8011240722900e41200082f0381240020ba0d65281aca303584a06b08c0041701a0920340540020b40c2550184a40308540610900c40e01840a00105605f0380bc4900082a82d93405b0280765280eca302c01403b2740764d80ec970299340530280764881401a02801403b09409c0d00ec2302601403b0740760d80ec170238340470280760880ec0b01d8150430480780e80f01b01e02a03c04c0780780f41201e01203b0280041500dc2e01b82c0370380041480d4a201793803308805e0e00c41a01802802f0280041380a82e01505402a058054070008250010460212480421700940a0108540210780440500841a00104200207c03649006c2e00e01401b0a80040e8064a20099300170880260c00541a00a0200130280040d80302e00605400c0980181100301600601c0020640040b80242a00102d00203c0064900140a0018540030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 2516 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 192 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_6 : treeBlockF 192 224 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_7 : treeBlockF 224 256 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_8 : treeBlockF 256 288 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_9 : treeBlockF 288 320 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_10 : treeBlockF 320 352 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_11 : treeBlockF 352 384 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_12 : treeBlockF 384 416 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_13 : treeBlockF 416 448 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_14 : treeBlockF 448 480 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_15 : treeBlockF 480 512 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_16 : treeBlockF 512 544 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_17 : treeBlockF 544 576 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_18 : treeBlockF 576 608 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_19 : treeBlockF 608 640 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_20 : treeBlockF 640 672 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_21 : treeBlockF 672 704 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_22 : treeBlockF 704 736 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_23 : treeBlockF 736 768 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_24 : treeBlockF 768 800 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_25 : treeBlockF 800 832 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_26 : treeBlockF 832 864 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_27 : treeBlockF 864 896 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_28 : treeBlockF 896 928 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_29 : treeBlockF 928 960 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_30 : treeBlockF 960 992 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_78 : treeBlockF 2496 2516 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nj_38_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_5 (fun _ h1 h2 => treeBlockF_at nb_38_6 h1 h2)
theorem nj_38_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_6 (fun _ h1 h2 => treeBlockF_at nb_38_7 h1 h2)
theorem nj_38_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_7 (fun _ h1 h2 => treeBlockF_at nb_38_8 h1 h2)
theorem nj_38_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_8 (fun _ h1 h2 => treeBlockF_at nb_38_9 h1 h2)
theorem nj_38_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_9 (fun _ h1 h2 => treeBlockF_at nb_38_10 h1 h2)
theorem nj_38_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_10 (fun _ h1 h2 => treeBlockF_at nb_38_11 h1 h2)
theorem nj_38_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_11 (fun _ h1 h2 => treeBlockF_at nb_38_12 h1 h2)
theorem nj_38_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_12 (fun _ h1 h2 => treeBlockF_at nb_38_13 h1 h2)
theorem nj_38_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_13 (fun _ h1 h2 => treeBlockF_at nb_38_14 h1 h2)
theorem nj_38_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_14 (fun _ h1 h2 => treeBlockF_at nb_38_15 h1 h2)
theorem nj_38_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_15 (fun _ h1 h2 => treeBlockF_at nb_38_16 h1 h2)
theorem nj_38_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_16 (fun _ h1 h2 => treeBlockF_at nb_38_17 h1 h2)
theorem nj_38_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_17 (fun _ h1 h2 => treeBlockF_at nb_38_18 h1 h2)
theorem nj_38_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_18 (fun _ h1 h2 => treeBlockF_at nb_38_19 h1 h2)
theorem nj_38_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_19 (fun _ h1 h2 => treeBlockF_at nb_38_20 h1 h2)
theorem nj_38_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_20 (fun _ h1 h2 => treeBlockF_at nb_38_21 h1 h2)
theorem nj_38_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_21 (fun _ h1 h2 => treeBlockF_at nb_38_22 h1 h2)
theorem nj_38_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_22 (fun _ h1 h2 => treeBlockF_at nb_38_23 h1 h2)
theorem nj_38_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_23 (fun _ h1 h2 => treeBlockF_at nb_38_24 h1 h2)
theorem nj_38_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_24 (fun _ h1 h2 => treeBlockF_at nb_38_25 h1 h2)
theorem nj_38_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_25 (fun _ h1 h2 => treeBlockF_at nb_38_26 h1 h2)
theorem nj_38_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_26 (fun _ h1 h2 => treeBlockF_at nb_38_27 h1 h2)
theorem nj_38_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_27 (fun _ h1 h2 => treeBlockF_at nb_38_28 h1 h2)
theorem nj_38_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_28 (fun _ h1 h2 => treeBlockF_at nb_38_29 h1 h2)
theorem nj_38_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_29 (fun _ h1 h2 => treeBlockF_at nb_38_30 h1 h2)
theorem nj_38_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_30 (fun _ h1 h2 => treeBlockF_at nb_38_31 h1 h2)
theorem nj_38_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_31 (fun _ h1 h2 => treeBlockF_at nb_38_32 h1 h2)
theorem nj_38_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_32 (fun _ h1 h2 => treeBlockF_at nb_38_33 h1 h2)
theorem nj_38_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_33 (fun _ h1 h2 => treeBlockF_at nb_38_34 h1 h2)
theorem nj_38_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_34 (fun _ h1 h2 => treeBlockF_at nb_38_35 h1 h2)
theorem nj_38_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_35 (fun _ h1 h2 => treeBlockF_at nb_38_36 h1 h2)
theorem nj_38_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_36 (fun _ h1 h2 => treeBlockF_at nb_38_37 h1 h2)
theorem nj_38_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_37 (fun _ h1 h2 => treeBlockF_at nb_38_38 h1 h2)
theorem nj_38_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_38 (fun _ h1 h2 => treeBlockF_at nb_38_39 h1 h2)
theorem nj_38_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_39 (fun _ h1 h2 => treeBlockF_at nb_38_40 h1 h2)
theorem nj_38_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_40 (fun _ h1 h2 => treeBlockF_at nb_38_41 h1 h2)
theorem nj_38_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_41 (fun _ h1 h2 => treeBlockF_at nb_38_42 h1 h2)
theorem nj_38_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_42 (fun _ h1 h2 => treeBlockF_at nb_38_43 h1 h2)
theorem nj_38_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_43 (fun _ h1 h2 => treeBlockF_at nb_38_44 h1 h2)
theorem nj_38_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_44 (fun _ h1 h2 => treeBlockF_at nb_38_45 h1 h2)
theorem nj_38_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_45 (fun _ h1 h2 => treeBlockF_at nb_38_46 h1 h2)
theorem nj_38_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_46 (fun _ h1 h2 => treeBlockF_at nb_38_47 h1 h2)
theorem nj_38_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_47 (fun _ h1 h2 => treeBlockF_at nb_38_48 h1 h2)
theorem nj_38_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_48 (fun _ h1 h2 => treeBlockF_at nb_38_49 h1 h2)
theorem nj_38_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_49 (fun _ h1 h2 => treeBlockF_at nb_38_50 h1 h2)
theorem nj_38_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_50 (fun _ h1 h2 => treeBlockF_at nb_38_51 h1 h2)
theorem nj_38_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_51 (fun _ h1 h2 => treeBlockF_at nb_38_52 h1 h2)
theorem nj_38_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_52 (fun _ h1 h2 => treeBlockF_at nb_38_53 h1 h2)
theorem nj_38_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_53 (fun _ h1 h2 => treeBlockF_at nb_38_54 h1 h2)
theorem nj_38_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_54 (fun _ h1 h2 => treeBlockF_at nb_38_55 h1 h2)
theorem nj_38_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_55 (fun _ h1 h2 => treeBlockF_at nb_38_56 h1 h2)
theorem nj_38_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_56 (fun _ h1 h2 => treeBlockF_at nb_38_57 h1 h2)
theorem nj_38_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_57 (fun _ h1 h2 => treeBlockF_at nb_38_58 h1 h2)
theorem nj_38_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_58 (fun _ h1 h2 => treeBlockF_at nb_38_59 h1 h2)
theorem nj_38_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_59 (fun _ h1 h2 => treeBlockF_at nb_38_60 h1 h2)
theorem nj_38_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_60 (fun _ h1 h2 => treeBlockF_at nb_38_61 h1 h2)
theorem nj_38_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_61 (fun _ h1 h2 => treeBlockF_at nb_38_62 h1 h2)
theorem nj_38_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_62 (fun _ h1 h2 => treeBlockF_at nb_38_63 h1 h2)
theorem nj_38_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_63 (fun _ h1 h2 => treeBlockF_at nb_38_64 h1 h2)
theorem nj_38_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_64 (fun _ h1 h2 => treeBlockF_at nb_38_65 h1 h2)
theorem nj_38_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_65 (fun _ h1 h2 => treeBlockF_at nb_38_66 h1 h2)
theorem nj_38_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_66 (fun _ h1 h2 => treeBlockF_at nb_38_67 h1 h2)
theorem nj_38_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_67 (fun _ h1 h2 => treeBlockF_at nb_38_68 h1 h2)
theorem nj_38_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_68 (fun _ h1 h2 => treeBlockF_at nb_38_69 h1 h2)
theorem nj_38_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_69 (fun _ h1 h2 => treeBlockF_at nb_38_70 h1 h2)
theorem nj_38_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_70 (fun _ h1 h2 => treeBlockF_at nb_38_71 h1 h2)
theorem nj_38_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_71 (fun _ h1 h2 => treeBlockF_at nb_38_72 h1 h2)
theorem nj_38_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_72 (fun _ h1 h2 => treeBlockF_at nb_38_73 h1 h2)
theorem nj_38_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_73 (fun _ h1 h2 => treeBlockF_at nb_38_74 h1 h2)
theorem nj_38_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_74 (fun _ h1 h2 => treeBlockF_at nb_38_75 h1 h2)
theorem nj_38_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_75 (fun _ h1 h2 => treeBlockF_at nb_38_76 h1 h2)
theorem nj_38_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_76 (fun _ h1 h2 => treeBlockF_at nb_38_77 h1 h2)
theorem nj_38_78 : ∀ i, 0 ≤ i → i < 2516 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_77 (fun _ h1 h2 => treeBlockF_at nb_38_78 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 2516 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 2516 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := nj_38_78
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def g_39 : Nat := 0x1757177f177f37ff
def ep_39 : Nat := 0x282080000000280000208000400068006800c8060206080608040012021220122032001454144014400400
theorem epk_39 : ep_39 = edgePack fullMask g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 8, g_31), (m_32, s_32, 8, g_32), (m_34, s_34, 8, g_34), (m_35, s_35, 8, g_35), (m_36, s_36, 8, g_36), (m_37, s_37, 8, g_37), (m_28, s_28, 8, g_28), (m_17, s_17, 7, g_17), (m_30, s_30, 8, g_30), (m_38, s_38, 8, g_38), (m_19, s_19, 7, g_19), (m_33, s_33, 6, g_33), (m_29, s_29, 6, g_29), (m_18, s_18, 5, g_18)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_31
  · exact lb_32
  · exact lb_34
  · exact lb_35
  · exact lb_36
  · exact lb_37
  · exact lb_28
  · exact lb_17
  · exact lb_30
  · exact lb_38
  · exact lb_19
  · exact lb_33
  · exact lb_29
  · exact lb_18
theorem sub_39 : ∀ b ∈ bds_39, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x23c6f87101e4ef6b9b574f34f9b50ae7345cc9aed1f0f45dbd0fcf420bd003000001 0x6d6f8d6e6d6d6c6f6c6e6c6d6c5f6c5e6c5b8c596c536c526c517b6f7b6d0b6b0b697b677b650b630b616b5f6b5d0b5b6b577b550b537b4f7b4d0b4b7b477b450b431a6f1a6daa6baa691a671a65aa63aa611a5f6a5b1a576a531a4f1a4d8a4b1a471a458a430a3f7a3b1a370a33296f296d396b39692967296539633961295f395b695a295769563953294f394b29473943093f393b29370933292f192b19273923486f486d586b58694867486558635861485f585b685a485768565853484f584b48475843083f583b48370833482f182b18275823381f281b281738136e7e7e7a7e766e727d7a7d760d6e0d6d0c7a7c768c6e0c6d8c5e0c590c520c511b6d9b6a1b699b681b661b651b648b5a1b560b4a0b466a7e7a7a7a766a721a6e1a6d1a6c1a5e0a5a0a560a520a4e0a4a0a460a421a3e9a3d797a7976296d396929653961292d392929253921787a7876486d586948655861482d5829482558216d6f7d6b7d676d630c6f0c6b0c670c630c5f0c5b0c570c531b6f1b6b1b671b631b5f1b5b8b5a1b571b560b530b4f0b4b0b4a0b470b460b436a6f6a6e7a6b7a6a7a677a666a636a621a5f1a5e0a5b0a5a0a570a560a530a520a4f0a4e0a4b0a4a0a470a460a430a421a3f1a3e9a3d296f396b796a296779663963295f395b29573953094f094b09470943193f193b19371933292f292d392b39292927292539233921486f586b786a486778665863485f585b48575853084f084b08470843183f183b18371833482f482d582b58294827482558235821381f281b281738136d6f6d6e7d6b7d6a7d677d666d636d626c6f7c6b7c6a7c677c666c630c5f0c5e0c5d0b6f0b6b0b6a0b677b660b630b5f8b5e0b5d0b4f8b4e0b4b0b490b430b420b411a6f7a6b1a676a631a5f1a5dca5b9a591a571a55c253b2511a4f8a4b1a478a430a3f0a3b0a370a33296f396b796a296779663963295f295d395b39592957295539533951294f394b29473943093f093b09370933292f192b19273923486f586b786a486778665863485f485d585b58594857485558535851484f584b48475843083f083b08370833482f182b18275823381f281b281738136d6f7d6b7d676d636c6f6c6e7c6b7c6a7c677c666c636c620c5f0c5e0c5b0c5a1c571c560c530c520b6f0b6b0b6a0b677b660b630b5f0b5b0b5a0b578b560b530b4f9b4e0b4d1a6f1a6b7a6a1a671a661a631a5f0a5b1a571a530a4f0a4d1a4b1a490a470a450a430a410a3f0a3b1a390a370a330a31296f396b796a296779663963295f395b29573953294f294d394b39492947294539433941093f093b09370933192f192b19271923486f586b786a486778665863485f585b48575853484f484d584b58494847484558435841083f083b08370833182f182b18271823381f281b281738136d6f8d6b8d676d636c6f0c6b7c670c638c5f0c5b8c570c531b6f1b6bab6a1b671b661b631b5f1b5e1b5d1b571b551b538b520b4f1b4b734a1b471b460b436a6f6a6eaa6baa6aaa67aa666a636a621a571a561a550a4f0a4eba4b9a4ada4792460a430a421a3f1a3e8a3d296f396ba96a2967a9663963295f395b29573953094f394b29470943193f193b19371933292f292d392b39292927292539233921486f586ba86a4867a8665863485f585b48575853084f584b48470843183f183b18371833482f482d582b58294827482558235821381f281b281738136d6f7d6b7d676d630c6f0c6b0c670c630c5f0c5b0c570c536b6f7b6b7b6a7b677b666b638b5f8b5e8b5d0b5b8b579b558b538b520b470b461b456a6f7a6b7a6a7a677a666a631a571a561a550a4f0a4e0a4d0a4b0a479a450a430a428a3f8a3d0a3b0a3a0a370a360a350a340a33296f396b796a296779663963295f395b29573953094f094b09470943293f393b29373933292f392b29273923486f586b786a486778665863485f585b48575853084f084b08470843483f583b48375833482f582b48275823381f281b281738136d6f6d6e7d6b7d6a7d677d666d636d626c6f7c6b7c6a7c677c666c638c5f9c5e8c5d0b6f0b6b0b670b630b5f0b5d0b5b0b590b570b550b530b510b4f0b4d0b4b0b470b450b431a6f1a6b7a6a1a671a661a631a5f1a5d0a5b0a590a570a550a530a511a4f1a4b1a490a471a431a410a3f0a3b0a370a33296f396b796a296779663963295f295d395b39592957295539533951294f394b29473943093f093b09370933192f192b19271923486f586b786a486778665863485f485d585b58594857485558535851484f584b48475843083f083b08370833182f182b18271823381f281b281738136d6f7d6b7d676d630c6f0c6b0c670c630c5f0c5b0c570c531b6f1b6b7b6a1b671b661b631b5f1b5b735a1b571b561b530b4f0b4e0b4d0b471b450b430b426a6f6a6e7a6b7a6a7a677a666a636a628a5f8a5e9a5b9a5a9a5762568a538a520a470a461a450a3f0a3e0a3d296f396b796a296779663963295f395b29573953094f094b09470943193f193b19371933292f292d392b39292927292539233921486f586b786a486778665863485f585b48575853084f084b08470843183f183b18371833482f482d582b58294827482558235821381f281b281738136c5f6c5b6c576c536b5f0b5b6b570b537b4f0b4b7b470b431a5f6a5b1a576a531a4faa4b1a478a430a3f7a3b1a370a33295729562955394f394b39473943093f393b39370933392f192b19273923485f585b685a485768565853484f584b48475843083f583b48370833482f182b18275823381f381b381738132c5f2c5e3c5d2b5f2b5b2b572b536b4f6b4b6b476b432a5f0a5b2a570a536a4f0a4b6a470a437a3f0a3b7a370a33195f295b19572953194f694b19476943193fa93b19378933092f792b19270923285f285b28572853484f584b684a484768465843483f583b48375833082f582b48270823481f181b181758136c5f6c5b6c576c536b5f0b5b6b570b537b4f0b4b7b470b431a5f6a5b1a576a531a4faa4b1a478a430a3f7a3b1a370a33295f395b695a295769563953294f394b29473943093f393b29370933292f192b19273923485748564855584f584b58475843083f583b58370833582f182b18275823381f281b281738134c5f4c5e5c5d4b5f4b5b4b574b536b4f6b4b6b476b434a5f0a5b4a570a536a4f0a4b6a470a437a3f0a3b7a370a33195f495b19574953194f694b19476943193fa93b19378933092f792b19270923285f385b28573853284f384b684a284768463843283f383b28373833082f382b28270823281f181b181738136c5f8c5bd4576c536b5f0b5b7b570b538b4f0b4ba3470b431a5faa5b1a576a531a4f824b1a478a430a3f523b1a370a33295f395b415a295731563953294f394b29473943093f393b29370933292f192b19273923485f585b205a485710565853484f584b48475843083f583b48370833482f182b18275823381f281b28173813003f 18 262143 7 127 11 2047 16 65535
def f_39 : Nat → Nat × Nat := unpackForestF 0x62bda53b4a22d1e5230a4b66b4c95851d895a12ac216842b003f 4 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 fullMask g_39 ep_39 14 bds_39 (dagTraceF fullMask rootStock 10 f_39) (cur_39 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39 : treeBlockF 0 14 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 14 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 14 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := fun _ h1 h2 => treeBlockF_at nb_39 h1 h2
theorem lb_39 : LowerBin fullMask rootStock g_39 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def wg : List Gate := [⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 12]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3903383680 * 2 ^ 32 + 3900753920) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3903383680 * 2 ^ 32 + 3900753920)) (12 - 1) := by
  rw [show canon fullMask (3903383680 * 2 ^ 32 + 3900753920) = g_39 by decide]
  exact lb_39

end PEqualNP.Outside.L_meta_89479

theorem PEqualNP.Outside.L_meta_89479 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383680 * 2 ^ 32 + 3900753920) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383680 * 2 ^ 32 + 3900753920) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_89479.table2_from_lowerBin (3903383680 * 2 ^ 32 + 3900753920) 12 PEqualNP.Outside.L_meta_89479.root_lb PEqualNP.Outside.L_meta_89479.wg 17 rfl PEqualNP.Outside.L_meta_89479.wfits PEqualNP.Outside.L_meta_89479.weval
