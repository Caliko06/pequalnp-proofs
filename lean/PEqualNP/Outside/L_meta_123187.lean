import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123187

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

def m_0 : Nat := 0xc000c000c000c0
def s_0 : List Nat := [0x40004000400040, 0xc0000000c0, 0xc000c0]
def g_0 : Nat := 0x40004000c0
def ep_0 : Nat := 0x40008000000040000000800000000000000000000000000000000000000000000000000000004000400000
theorem epk_0 : ep_0 = edgePack 0xc000c000c000c0 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xc000c000c000c0 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xf000f000000000
def s_1 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_1 : Nat := 0x10007000000000
def ep_1 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_1 : ep_1 = edgePack 0xf000f000000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf000f000f000f0
def s_2 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_2 : Nat := 0x100070005000f0
def ep_2 : Nat := 0x40008000000060000000a00000000000000000000000000000000000100020000000000010004000500000
theorem epk_2 : ep_2 = edgePack 0xf000f000f000f0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xff00ff00ff00ff0
def s_3 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_3 : Nat := 0x5100570055007f0
def ep_3 : Nat := 0x40028000000060000002a00000000000000000000000000000000000100020000002000510054005500400
theorem epk_3 : ep_3 = edgePack 0xff00ff00ff00ff0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_1
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_3_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xce019c032826500ca01861f0c06082c1017e0afc0529aa4034606880d100a103420284050809c0b38026814d009a0132065c14b017a3853440540001 0x14b801e25000e8a8000614000368801b23800051a00684e000526800183800141a0006d400030a000094c000c0c008117803e8b401c45600ca290060d6802e6ac001b4e000da68002934003492000a45000d2080068f400346a00294d0040a4800a51402c28201513900a0988006134003092001845000c2080060e4003062001924000c28000652000c0b800294c0068a200304f000126800b01400489e00024d000c08800284c00141e00020b00244b40112560080af003c56801c2ac00a1520014a7002052800e28c002942000c9f00024e800126c001932000c9700064b400a0bc001852000c25001011800307c001832000c1500060a400604c00182100180b00060541208be08d45b04422b820914c0036be001b5b000dab8006d4c00369e001b4b000da38006d0c1004be07d25b03b92b81c894c0dc49e06c24b035123819c90c00347e001a3e000d1d80068dc003466001a32000caf817c5780032b6001957000ca9800654800329e00194b000ca5000651c0a228c001943000c9f80064f8003276001937000c9980064c800325e00192d000c9580064a800324e03e126000c92800617c06c0bc00185b000c2d000615c0420ac001853000c29000613c00509c00184b000c25000611c02608c001843000c2100060fc00307c00183b00041d00060dc00106c001833000c1900060bc00405c00182d000c0f800607800303b63834fb131a5d7b8d1eb766875ae24fac0125d5f491ea7848752d23fa8a11dd3988de95e46744214f9e78a5c77851de88286eea13f70109db4704dd9ae266bf812f5e8895ae0849d4882469aa04f4b5025a32811cfee0867b503f3b901d98dc0dcb3206653c02f28a815925009c8060462a701f0ff00d824805c00202600001f 15 32767 7 127 11 2047 25 33554431
def cc_3_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcadd06e81740ba05d02d0768080d4002000f827c03e01f00e066e0b509a80c83620b101802b435a02d01602b0052180a4000000 0x13c97a61294b24a9248c068f80d194815a8a2ad0c53a08a10193e03264064b80c968185a440ad000b80c16bf02c0603c060740e2a0095472288064d00e2f01c5d7a6baf0d5501a682b497668a0ad040d2e81a550149a06924052281a41742b2e054590a6b71495e28a285040c2c818510309a061240c2281841038a0a00d189ae02b50014b8c0940302e01850160280257118122c14403268060600dae01b40526a00a9414122250344c2a090501182401c5e038bad4d7415ac9c355056a2d0d3599a280a5d034b2029540d2881a4d0348ac857478acaf1555c2a2b452558a08192e03244a81780c2e81859030aa061480c28818505409c061240c2101841030749c0d80c17018220303a06069100b01815 13 8191 6 63 11 2047 19 524287
def cc_3_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8007e17e07e07647417406c46c06636225e25c123d2202011e11e01451211200e20c10c00c0063060022020001000000 0xbc08806d12e11c5b13452068060c00da858150030a0a01100da25623805068065300c0c4224403020068e2ea2f5a452b26b55cd580da701b4d03492069040d1e81a35aa29b24516a09cd31310325c064880c2d27056a409c06134141f0183903064060c40c180082a0104c100780c0ed00444a08938512689e01924480a8980500c9242130940988c15239a846250032a1108e00c9c42244 12 4095 5 31 11 2047 19 524287
def cc_3_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xba1a6aa60a41a21a20a018e98e08a28a08a072c7017006e16266205094e14644414402eb2e02c12c02c0263260222011 0x3f80e4813403251f8491d0362d064240783c0b00c1437024030411c49230920605cf88d9ed1800db67a360f22d80658228927806c22058e4171602a7625cea4a9d09300d2201928e6248e01b158320a02c03050b80900c104412405069c4d200da201948e02890c49378225415403251b4490142e1505410058060a014120182003091a49000cac49154d60b90851349aa5315482268064a340920285c280a80a0b00c1416024030419857321ae632500c0b8060780c0901c5e038bb74d3729a281a49034833c53710a28192e0324406169502b610460308b80110280f0181d 12 4095 5 31 11 2047 19 524287
def cc_3_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x980b30025c0cb0196012a06500c98193012602401bf91329a6204a441480290040248000f021e003c004468880100220004000702041406040018000 0x961545002227c0f00304801814014260020912a2a801950058160065412c280950485092f2789493a4949c2464d91f2688c9322b49815600c970064b52e0b49405600c170060b4010580181e00c0efd917fe68b7f0457f4a29806d7fcc6b601b57ef1a9806d3fba69601b47ec1a1f5c97f9c4bdcb25be412d71095f584ada5253c512962093c0549d8524bba9255d091ec048d5c2430152156c8fe9a47c01a3b0051d0068dc0146d4c2339f9194ec57e6e2b72515a8e8abc00559f42a6f414f788a5bb851dd4286e713f00c9d8064ddca2660192f00c970064b5be0be0185b6782d31415d5a0ac018535402780612d4608e0184300c1f8060ec0306e0183351017a4c0b80405aa201f4980f00606c03032018131f009006044030805d15c00ca80f41b0680c82005c00c2c244150030a05915400ca423c510050b818054014260061211c088018402c0a2074091184d88b260450b6006580ae2888906c00c34070190030c03c05c1982a00a1302e088028240149a00a0d10e69001b4443124214910032908414401426006121060880184000c2013c570032a081054 15 32767 7 127 11 2047 21 2097151
def cc_3_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03a2740e81d0390f20e03c0380700dc3b8360ec0d04eddd03a0740d8924a40404784f00aa04800400000 0xbf05cbe034bd02c01814b9350b715c7f02cb115001850af04001c5e01c5dc115e97159c4152c3151c2150c114ec0149bc142bb141ba13ab8136b612eb5122b405e97059b3052b2051b004aae0460181e0181d0094002930ac25802a5002a4cab248a724402a40aa148a9144018100094c018180093802a5c08258a725402a50a624802a40a515ca4150018400402c01a3c0192c018280182006044 11 2047 5 31 11 2047 20 1048575
def cc_3_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83b0360644c8190310e01b85686d05a0b4149280ab3540a8150205400784f01c13801ac3006004400400000 0x17e11374a26e13c01a481605364266982c01aa1a40702ca86984ad208c03068060b00c2cde4bdb694b69256c24601c7c038cb5cad6b15601a5c034b7542b00c55d405c030b744166801e01832030480608e6b5c02ea00197331280305c00ab801523393607a68cb4c994983252c64250c72d98c580062c00c18018216252abca305b5c 11 2047 5 31 10 1023 19 524287
def cc_3_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa614c290d209511ce3844388104db5b51682c4d80af14f09c129241408788e893a224314600b11602c05080a 0x3043fcae7f154fd29803513f09e7d92c0183186053e1240164044021f0d23b4a27b044f62900550002987cb4801e89ee9600b280164c01c914e910072000c48f50888604006a600d4402eb9e6d53c89e0054c00a9005970072c53a5401ca1e09200b207785c018a1da531081000d4c02eb9d8d53ac9e2082000a6803080029000648e9480038f0031c0063401c60034b0061c7403401820034d006107334c00e88038f0069e00c2000aa801543913471a60ce4b9c49632d2a05250e12b1c0553542a0282c 11 2047 4 15 10 1023 19 524287
def cc_3_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8826af6a06816236016005a35a05a05a04e64c14c04c04c04c04444404404404214203e23e03e03c13c03c036301b000 0x12b11f1409223648d180036d922360671360069a1964c801a609092c480942382b11e06c00c302600708a021161508c128454542060a0019508c1a8450542040a11635c8a9a8006972284a10505c00c28006d72202b90f134870962bc052146a00195c840a6414142066a10225000ca8471179f68bb1b35e8d1a946497a2e4a51215e00cacc4c548032a201950890a74445261a2850c1418589d4244da0e25d061228202f006166020a4018516b0252b81193003c1101d 12 4095 5 31 11 2047 21 2097151
def cc_3_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c8780de9bc1782a2c868c3182303e47c0f81e0bc0780e85d03a0740d0d813005842484006108208400800 0x554005409f2689ea606725c00e5865a5400e509695400c589e0540154c9d1449c93c00534058148e2649c13c4c82c240204b81c00c10881449a9449a13c00d24588149894c00d50959449513c588144a8545882c118549382c9b25e99a529924a9824697a3e97232969568e1559612e9492d6b85a580564c82e0902d9401e00c199301200c1123810230100055c8f85c 11 2047 5 31 10 1023 20 1048575
def cc_3_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0e603187707b60db02a8d540aa05112881440a2051027853c09c0b46978ab815a0ab09580a815402a015009454a02309102022 0xaf94c0175caf354ae93c00e48a02400063400d3400d2c740344d82ca2a3401748acb44a2a488415400d445b8440164caba446623cab024a925ca8a540052cad35a00f56ac25eaaa5aaa256a9a520164ea824aa7a460164200e3ea023d9795a8395600d397313100d2600d2500c5a5b056a702600c254d81e00c1900c1200c11a034c00f4400e3c0053c4d03c66134015340054800448662500154ca3144a293c00d24a201400540004400053400f5ea5b52a534a00f469725a8325674a3d00e35a495ea415aa3956a19520154ea114aa09460154200d3ea013d0052e00d2a00d260052200c5a5a85600c3d00c354d02e00c2900c2200c2100c1d0041900c1500411 13 8191 6 63 10 1023 20 1048575
def cc_3_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605a06c05600ae0d702b81485a20b18158cac05602b01580ac04c2a60108a840400a000f827813c01d04e806443009800030000 0x5f80d00529001848669ae5a4512f22780093400c925e0050030518445ec02295fcd26fa6833225a8592b3dc935e048b7c15ebd8ad5e855aee2a4a7146b38a2dd84f80127400936a109900a4b8032540192601491368169740acac04d53022a740b8960440801d00c0caac0540302202a5cb39245789014a2b8ef05c4e016334d70014b971250b80ae5bc172d26896d2380051a4284d1720696b34cb49a80025300149801b44b211c0028d00506800b4cb9a2f5c916adc8ad6c452b51ad5a0d5ace69d5d34d00526d409240148b66241980ad42455aca29d6314d7989cbb04c5b00b4b8056b10275841353803c49012 13 8191 6 63 11 2047 21 2097151
def cc_3_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc806402e8f5c6ae05216901480a40520260d300980461a3011808c046023010062d5140868e34014186102821400a00500088001 0xcf14cce944005349a12cca9246e018c70149a14a871466e04a5e8464f81e268120154ccd144a293c00d24c6814cb94ccb144ca93c00d3400c18c60140154cc9944c913c0053400c1805814c804cc7844c703cc68345882cc60249ea5d99a5a86a56902556715ed215d0154ed194d0154cbb94ad1146d0945d014401542cf93ece13dcd93c0053a00536cc93500534a1932cc12e9992d00d2a00d26ca12500d24c89227185d6d85a5e056640554f02e260220501d6d81a00c19c5816650156101400c11c3a4801640c4b4800f44c32580165053a44549447a844c3b48af9447b044c335cb3b540153c4e83c66944c1b48c1244b5944c084400534 13 8191 6 63 10 1023 20 1048575
def cc_3_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09249209208858808808808808238208208208208207857807804b74a046246044142142026e2411a51a00c7006000 0xcc35cdf12e00a943620b9bc35cdd9a80029736c2b9b005c005ae6dc9436c2a000c5cd992e6c8943622b9b0150e1a2f699177846bdc135de01ae00ad66dc6abbf352015a880ad437a4bc00a5d0052e554964014abba252dc928ee09436a2bdb415dd782f6b81775a0b9ab15c8f82e2800b13e059a436cd51b2430993522b9a8154d38a60065134c278fb12c00c922ec1913c078018186180a002552d22899e13c0149a65c493200280294cce89e6684d26a259961246e80c63c0526a2950f1466e8252f81194003c4e012 12 4095 5 31 11 2047 21 2097151
def cc_3_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0ad08ce1cc1cc0c44b48a86a80a80a61a60a609c59a19a07347016465295205202762602602601491210a40a00a0005 0x14914b240a991e7948e3c446943230f089c7804d003071df034bf92c00a940014914a240a811e00a8e0054694223000c08002902fc2900294001490768082fa4b002a500151e7708e3b646802a3000c1c7640d39a4d1a42606592a380552780a8a102c005ae74cd70056a000a5ce912801817001699cc45ed222edccd3405693d6345015a0802937aa49200a45a9920cd856a242add4146e88a2b78169820add0046e7822a840789e025ab154014a65a45128a2780093400c9202c0539a6d9c3364889327304f003250fb1206003225c070030213e25d9092ab2c55b862aa0294ebd8a572851805285c913e0049d0024da902659112e00c9500649b30244e405d6482a83c07403032e201500c08f1d1b38c8c001b6ce29b03389b3864b1aa250638b64781b0012b802b5cdf12e6f0943660b8cd35c0152e6ec9436e2b9b205c 12 4095 5 31 11 2047 21 2097151
def cc_3_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x855610084021007c11f007a05e0164298816201586560150148191024008f813e00e03320c68c18046000c183000c0030004101000204001 0x2a445fa8916e9e457a6114c01b5f006d6c01b57006d4c01b4f006d2c01b47006d0e9625fa5496e8d257a2094e8524fa1092e82247a0090c01a3f0068f801a3b0068dc01a330068c80195f00656c0195a00655e7d15600654c0194f00652c0194700650c0193f0064ec019370064cc0192f9e44b80192d00649c0192500648c0192200617e7105e00616c0185a00615e6d05600614c0185200613c0284e0061366204c00612c0184a00611e510460061162e04400610c018420060fc0183e0060f60b03c0060ec0083a0060dc008360060d6000340060cc0183200609dff0260060940181f0060780181d334d3000a4c7f0901fb04c006501781405cc971fd2587e89517725061092002a407e4561f8154006161f705400a53002a5c5a895002a4c7d4921f424400a901691447c89b17b2685b8991f126000a9316824460c92002a4000a4800181000ad018214800a500019306045200294000a4c1ef348006d118025800a94002a4c7b8921ed24400a901ec1487ac510018487a81114513c56893000a445548f1e823879c8d14823079092002a403308c1e302c00648144120 14 16383 7 127 11 2047 22 4194303
def cc_3_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9802600921a48092024808c1a3008812200880214385021018401f867e01f807a113ac4e013804e013804e012064801200480108618a8018 0x87dae43cd4001cb8e92508742e0031421b2990d1444e49e0034d0018310c8145911c0038d0018710b834848984281300188109244007a7003d3401a7a00d3583824c201060e095068460060f0030762c69f15b4b8a1a3c46d0c01c9e00e4b0072380390c01c7e00e3b0071b8038ce2129f1014b870a3c3050e1627f0a93b84c9bc224cc01a5e00d2b0069380348c0189e00c4b0062500311e0f08c00c430061f8030ec0186e00c33006178030ac0184e00c230060fc180780183600c170060980304a086b8017500032e40e942060b800c5000aa640851203278005340060c40405002e9e0174b00ba3805d0c00c9e0064b0032380190c00c7e0063b0031b8018ce0a29f0494b814a3c0250c02a7e0153b00a9b8054cc00a5e0052e0029580149c00a46005220062780312c0188e00c430061f8030ec0186e00c33002178010ac0084e004230060f80306c0182e00c133392f34c968cb4ace625200b272ba928a748c016420071f0018e800c6c00e323ecad25a55801a5c00d2d0062d1aa1580305c00c2d00c0f0030640182400c11 14 16383 6 63 10 1023 21 2097151
def cc_3_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04d026811c68e047021890c086042061010807c23e01f00e841d60e006043001800c005042801400a005001060800208004000 0x11f14c4e8a247a4f001a6800c188f00a4748e001c6800c388e41a46c13001e9c00f4d8c424c6610631095180460060f0030764f69f2734b92da3c8cd0c01c9e00e4b0072380390c01c7e00e3b0071b8038ce4429f2194b8fca3c7650e3827f1b93b8d49bc684cc01a5e00d2b0069380348c0189e00c4b0062500311e3208c00c430061f8030ec0186e00c33006178030ac0184e00c230060fc5e0780183600c170060980304801891168448a8ae4525422747000e348989c44a4d00187112034006244441120e03800c10 13 8191 6 63 10 1023 21 2097151
def cc_3_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa404c1a4872408e147023810468203d11d06e807401498a00482240120090040220010008004001430a004041820c00600300006 0x6d125e2380028d0029384284d002834006d200184894011001b50930542592380068d2491389604d00183891c0d2562380068d0018388e40d000b408d81300184098517a6045a97d15a5d452970d7a5b35a968d5a57352006d3801b4d00293401a4900291401a410068f401a390068d401a3158c5340294929c514029419544f6371399504d63413100616a5305600613401849006114018410060f4018390060d40183194807801812006122500449345724c1509288e001a349244e2481340060e247034006122450448c40700181074cd72423500069724125090017001850 13 8191 6 63 11 2047 22 4194303
def cc_3_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9024978f0e2c48b01d957601d417405cc17301cc0710951d54015005304e5a3900e403900e403900cc63300cc03300b4603a80810104001 0x1c5e0071767c1599fc5440192e00648a7e05e0061746005c9d4138018420060f40183a94c0d8018358c80d00182e0060b60f02c00609401822354058018158c41120e03c1fc0527305c9d0132300348340b27c15a9ec5580192e0064b67205e0061480184d00612a520460061162f0440060f80183d8300f0018350060c8030260060967a0160060543f01400315001850006d72740549cc11001c5e0071766134d00ad267834500ad0400a4d00692400a450069067715d9d8554ce14d660525d11456445040185a006166750560061440184d0061280184900612275046006114018419c80780181200314001c5e0071767035d00ad665f35500ad4400a5d00696400a55006945b415d660564cb1556445466f14d9b85140192e0064880185d00616401855006144018490061040181d0060566a35c00ad4001a5c9a49426805c0061400294c9985126513c0064d00181899005002b4f00ad2c02b4700ad0c01a4f00692c01a4700690c01a3f0068ec01a370068ce6c14f9ac52e6714798c50c0293f00a4ec0293700a4cc0192f0064b80192b00649c019230064880184f00612c0184700610c0183f0060ec018370060cc0182f0060ac0182700608c0181f00606c0181700604c01848006d117015c 14 16383 6 63 11 2047 22 4194303
def cc_3_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa955292849385982499615d0437663721b80d446a03311980c445e226c52488a44121e90c965c42a20f3064a2c30b584880cc003 0x2a126ca809829f06c0061a25f0640061800284c9681122803c00a0d00284c9641122703c00a0d00284c9241122603c00a0d00284c9601100283c8940b00282400a132470448900b002824006d12272380028d00293800a0d29d348006d129c248a6c91001948a685100285c95c1500284c006122990440061022303c00a0d05004c9140d22202c006562971549dc1b26f064338170018586d0150018509b0132440448840f20a0349f04b0019209ac17243054880132090443ec0d0fc02474c1329404487c0f20803400a132920448780f0028349a4132410447480f2900349a00f2400348740b206024a4d1b291460006db28f360a385b0019607441b00186832c190018609d81726e05499c1323f0448700f2050344b40900284c8f81121b03c00a0d26604c4e81121a03c8100d26504c8f41113903c80c0d26404c8f01121903c8080d28c25ca2c9528a24c00691001928a244926305c8ec1521804c8041113802400a132560445900f00283400a1323904485c0b002824a1cd2001b440065228614400a1725505400a1300184858c110018408580f00283400a17237054854130028443ac0904a0448d80d21402ca049028315c0065400285c006160a70540061400284c9501121303c00a0d00284c8480f28135400a17234054844130028443c8092330448400f00b014 13 8191 5 31 11 2047 22 4194303
def cc_3_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1038203000cfa19e03380a6c0cc0398013002581498393012602480c90092012402440c28c84030801b4b8e51190630043850681051006080410001 0x20900181cb14d6801b56b10d2801b4600697ac3252b0892801a460068f801a3db0456ac01560064e6bf13126c4b40192a00649801925af816abd05600a13802842af00f40083a0020d80183526c0b40082a002098018250020900181e006076b2044ad8132b0034ab411000a5cad4172ac034ad8552b504400a1300283c00a0c2b1240002532b214aac051aaf13eab84caad04aab01180283e00a0c80082a0020980181e0060740082cae896ab9256ae056ab715600a538029420024e8009360064b80192dad0178018520061340184aacc11801845aac1100183e0060f40182aaa809aa9016006057fe45ffe516ff5457fb914c01b5ffa4d6c01b57f90d4c01b4ff8cd2c01b47f7cd0fde25ff7496fd725af4c95fc2256ef894fbc24feec92fba247ee490fb823f0068ec01a37edc8cfb515feb457baa15be9456ba3157e7055b94153ddc54b7514f00a53b7014bd6c52b5a147d2051b4414300a50b4313fcc84f80193b0024e8019370024db30133c884c80192f0064b80192dc7417f0d05e00616f0805700614ef0052bb013c0184bb8c12ade047b18118018430060febb03e0060ec018370060cea80320060ae7902a0060a4a202724c09801823006084a201724c059ff015178132500348b40b001b48006562a615498417001858a941500185000a1325c0448b00f002834006d100285c96c1500284c006122a30440061022b03c00a0d1700548a80b24c0448a40f001b50 15 32767 7 127 11 2047 22 4194303
def cc_3_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e5c6063011808c042120050007a1ba0dd00e80720b901c80d836c0330d884bc25c0ae01682b0115108083821810810400182003 0xb88972e125000a5700815829c5500295000a532df14400612001840006081fb044006d12dc238b6c4d2da03400a1300283c006d42d705c00a0f001a4400a13000834b4cd4001b44b408e04a03400a5300184c0060500294c0060600284c00a0f002a580068d00284cb7517ad9452b60d6ad6356006d3801b4db08926d52410068f401a35b5056ad2156b4453acf14d270516ce142b344e6cc131b2c16aca05600a13ac904d00a1309c04500a1080283eb200f40283cb1c0d4028320020a8008260060780181d0068d00083400a131e302400a13002824006570009340064b001834 13 8191 6 63 11 2047 22 4194303
def cc_3_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00b00b00a46a40a40a40a409869429409408c488255a5215205204094004004003e13e03c13823610b60a0062060003 0xbfca55fc51afd0957e0460060f003076fa2957c946be0255ee1180183c00c1d00616003072f4095798460060f00307401a4800c1cc192d60895b022b580956006970034b4050bc00c5d0062680312b0008c00c45bec220030f80187b7b03c0061a8030c80185a00c2abd413003096f2049788160060a9a205000a4977a48bb922005572ed2a80154c020a42c251002a8002044b9c2e5ce1100185800c1c0060e003d2401e8375a5aba92b5d256ae82ac0154e00aa10014e800a6c00d2e00696dcc178018a402046006228030f80186400c2ab94135c80580182b7024400292001d02e026000c40 12 4095 5 31 10 1023 21 2097151
def cc_3_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x88074a7407407217017007007007006a36a068168066166066039738036136034120a200184180104100084004000000 0xc8496320254c7c5b31e1643385700f1586b85500a15000618001820c141130735cc58d73152501401730335c01811001c5e007176dd34dc70d171b249b0c9071a15ac64558a114dc6052b17146c505171305dc4016b12056c44154a104dc4012b0f046c38115ad0440060780181d00249000c50c309b30b26073c5b00f16832c5900a160c28573091540141b0d5014bfc112fa03c34c09307014c14172fe034be40b0d2014bf4112f803cbd009303014018172fc034bdc0b2f3014 12 4095 5 31 11 2047 22 4194303
def cc_3_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60a87a80a23a20a01a009a39a09a096292257e5224664414214013e13e03e03e03643413403023002c2054021020001 0x2b48cf8d100c248cd455000944002120b704400a9333c244558090019280249000094c0021033514c00614000934c900534135a006d5801b4ecfcd0b3d25ecec96b3a256ce494802a4ece092b3724600a90801a3ec948f73615acd055801939ccc4c40092d0064a4009250064840183d0060d40182d0020a401825002084018190060472413c0020632524c00691001a3c0064f00092ccc405002934006490018500065200294cca45100c13c5100500913c0024d324014c900f00081ccbcd2801b46cb896b2d256cb057b2b15aca855b2815200a53b2714ac98518029420064fb2513d0064b80192d0060a401821c8c0580181500249000c54 12 4095 5 31 11 2047 22 4194303
def cc_3_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80b80b238b47e67c17c07a17a06e66e06c16c06636416216206016006005e15e027c260241202165087080042040002 0xd780f35d02c0020736f25adb495b6c15eda856b69156d9c54807146d445176613ed944f76213c0024e800936d844d400934c9c4c81612ed7c4b75c0162ac0540295cd44523461400061609c054b1c110019485bc1700d344d588e000a3400a4d0018382e40d00d3500025335213cb804b0018280029334e0240025335945ed6116b57456d5514b5435ad4cd5b5134e020d3400a4dce092400a45d409074f239d348c74c15ad2c5580294d006524029450065074a139d244c56104d006124a7045006106ed03db7c0d74714c00a5300081800a97346254bbc4f00812cd1405001948c94500009340064b2bc04c26c0f0018300308d3420240248d340024 12 4095 5 31 11 2047 22 4194303
def cc_3_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9449409409409409408865795604684224203e23c12e72a22a02622412401e31e01e01641600e40e00e00a2081080004 0x380289bf93c002926f20537d099be044dec1e6f40d3790580041ce4d2d722958102bdc815d00aa771e53402a99b394ae38a371a5178a28801542e249f70c4f7832780053a0029b7024d400a69941320dc976fc4b77802c650153080a6ecd2001e89ba15800aa800e512c80a800c48b242268e51373279b994cd48a2001063744b9a8a54dc8a6003512e12780152cdc40a6c88f01a249b715cd8c960345236b278005340749601a51368278005345e00a6a451000a69b012cd780a6c852b6328c0493cb81226c08f000a49ae824 12 4095 5 31 10 1023 21 2097151
def cc_3_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0cd01642b005412a01500a805402808f926c43601710b024842400d146803401610b005802c00c286003001020800010000000 0xe58053a245e03d177a135d00ad675735500ad4400a5dcec96400a55e809443215d0065642f1550065479f149e785079d05e6b8175ad05c006164cb055c0414801851c4813b1e04dc2411701042ba00eaca036af40bab70229ec06894016e6c57396014e5855000818e409b39a264e6457398154e5c53001944c844f00f12ce540538c144e144f0019242c40539215ce2c4d38412c2bc050009540345138813c00a4d37d01400a5338713ce084d38012cdf00538c14ae2c51b8814ce1c51000934dfc4b37b014e1452b8414600a533821440304f37a014 13 8191 6 63 11 2047 22 4194303
def cc_3_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xfadfa0f05de9d83c69be4aaaaa09899809809619609419409215db5a15814c64c04c04a14811d61a106a041040040002 0xec09b39e264f04573c0154efc530019440484f00f12c0064a00192402848001818e54053bd348006d106b144006122c904400a9734a25400a4b00192800649008120b3415001818dc40506f15c0061609c05400a973492540204b00192800649002920b3015001818d14050019340064b09b03c0060c33324c00291001a3c0024b00192800249001920afc13001818cc4053b626800696011254eb05a3901600385531306c28417001850e4851000954006d700a45ee411775934d00ad27b434500ad0400a4decc92400a45ce4907b215aec4567ae156ec05443214debc52801949006523ae1460bc51401941c7c1770a0553381340184973c11401841e6c55000818eb09b3a2264c2c4f00a12c25c093ab0140024900081c03855ba215500a53b6a14aea451802942ea04f80093a0024db2b1320b84bba712dc4017b02052ba412acb046af80fab80329f00a897026e98058e201525409001a68044993a42580405b3a2158e685430e06c0061831105c2500500095c00257095024 12 4095 5 31 11 2047 22 4194303
def cc_3_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc4a8aa80a80a80a23a206db6c06c06c05a95a05815235015004a34a04a04434214203e23e03e03e036401b000000000 0x449507815428417001850f48d93b126ce7c9900a12c0064a00192403c48099034006063ab014f6c113da03c49c093b225eed8977a4255e4c94b6f24ad3091b3623ecb88c811156f485579312d0064a801926f7049401924c6817b06052bac12ad4046b040faba032264098fb025f6406801819f6005801811f591b3d5460006db3d4360f489608116cc381b001860260093c6050f38943cc15cf1414001850f38d43cb15cf10143cc250f2c543c805c00610001c5cf20173c635cf14d4001a5cf10943d245e049177d135ef40d4bcf25ef3494bca15ef24577ae14ee4450b6d13ad2c4db3412ecb448bc705e006167c305200614401850c6413b04042ba80ead2036b000bab90222600592d015 12 4095 5 31 11 2047 22 4194303
def cc_3_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc11802e9dd0b654a688d019e31a6304518a114219421714e01a9b50664aa548a815009c4fc13c2244045a80b 0x80496200a546b2572001587fe551b39505ba17000c50005531fe93c0014d00144c0050f00155c6a85500154c7f8521fd9440055016c054003121fd0445ae0d0069442de151fc16c6d45a1ab9647ee5800154c6a6511fb06c0031816b044003490015340030e00143c7e8d2000f447e6921f9244005531f89487e051001540003121f7844005531f69440184f1a103c2ac0b1a094c0015119d93c7d84e1f59346564c16284c0030e1f503400349000c203c60b1f42387ce8d19c93c7cc4e1f29346504c16183c0030c00155c69e5500054865e5019c13c0054e00153464e4c000c585881316103c0030c00054c0124f000c28005131a70446800f0004340050b00155c69a5519f94c0015100153c7c44e1f09340054c000c580030e1f0034 11 2047 4 15 10 1023 22 4194303
def cc_3_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1115ecab80d700ac055606ac05580a7094e028434f829f010a6a100c2008400fc19f803c067800ee05dc03b017600ea0558f81d3020202040400001 0x1b4e00369a00a9240152080094d00128aab41260f820c4034f87e6970e8d1e1b1a1800a4f00349600291c00d21800a3f0034760028dc00d19c3414f8662970b851e148a1c2713f8482770884de1009980192f00125600249c00c9180184f00309600612800c23c1e0460030860060fc0141f00083b00306e0060cc00c1900182f00305a0020ac0041500082700104c00609400c1180181f55603c00606c00c0b8018130030240064920d92800185000329105cd70015a8000a5c00c0b800a5320a8a200c13c0012680020600580a00913c00103107096a0d12b001a3e00346506457a0c0ad4161568282a400a53a098a54121460052840064f80049d0009360032640064b800c9680183d00306a0060a400c1080181d0010320060540040880084881c6b800ad400052e0cc25000c0b8002140014a640c14428a2780024d000c9200b014001080006542030a841025e81e4b503495a05929002a4e81449502491801521001a3e0014740028d800d1940815a80e2ac0064f800c9900192e00325a00616a0282b2aa02e00305a0020a400c128018220010420020815500f00181900302400604648a2f802c5b91a8ae00b14c005af801b5b0016ae006d4c005a7801b4b00168e006d0e4512fc8825b9044af1f094c01527c7824b8ea48e00a90c00d1f800a3b00146e0068cc00caf80195b0032b400655e390ab00195300329e00a53800ca580194700328600650800c9f80193d0012760024e80049b80093600326a0064bd5409700192b00324e00648c00c9100185f8d20bc00616c00c2d0018578c40ac00614c00c2900184f00509c0061362b82600184b00309400611e2102300184583a08800610c00c2100183f00307c0060f400c17c1102e0030560060a800c13c040260030460060880040f80081e00103a00649000c201fb04c 15 32767 7 127 11 2047 23 8388607
def cc_3_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xc06030180ab542a1509348224fb7c3c5e0f05fae170b85c2391065301808840158a01801 0x19721f25087a5721e150876170004508728e0006348704e21b9340030e0014340031221a8445640b15681c0030415881c864d7218b500019721825085e17000c505600721694c8585121593c0014d000c18854052142380018d000c380050d15781c84c4f000534001062128148424c21184c00110210a4455c0b00141c00304000424 9 511 3 7 10 1023 22 4194303
def cc_3_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f023c0891a240890224083196e85a0564159016405901544550154055013c64c0d30047150c441090403c14f003810d4304c41000208002 0x117cd70015a8000a5c8bc4a117417000c2800294c8b62891684f00049a0018188b202800ad3c015a5802b4700568600293c00d25800a470034860028fc00d1d800a3700346718453e300a5c5c1478b028600a4fc0149d8029370052660064bc0049580092700324600613c00c258018470030860060fc00c1d8018370010660060bc0041580082700304600607c00c0d80181700302600212000da24542508a62b914854000428001b448a04700028d22789c44e134005068006d2000c244410440036a00029722592843b05c0030a0006d10b211c000a3400506911491000ca200194c88e2780024d000c0c4250140036811144c2118260018400056a000a9600152845645e8aa8b514515a26a2944c35e0056b5128d58015a9001b4e00369a00293400d24800a450034820028f400d1c800a35003463124536098a4c0914589028200a4f62309cc4413500526200616a2182b00284e00309a00212400c228018420010820021000141f00183d0050780060e400c1a8018320030620060c000c1680082a00104c0060955980f0018120010911041100141e001830 14 16383 6 63 11 2047 23 8388607
def cc_3_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b14391ed8f22780bb85b16d616a0b1217c6be04aaa501242920461a2851408053f0907c8004002000d946c034100d0000000000 0x45904c85408800a532160a200093401602800a9724012a47f24c0014880064a23f09245805c8520a90500b000c1447d02400304111c1100481a4250440032991ec9300052200295c0032511e84900142e4460548260580060a23c812001820846068006d023b8ae0019508ec0b80061620482a0018500050991101100049a41f04480c02800717800e2e802b590056a20029740052aab81598e82a31cc17800c2ec6a04e0030840060f400c1d44303600306b0780d000c1700182d00303501405800e2a46f2500030a0ad807000cae46c35c0056a0002970e912800605c0016b800717800e2ec5634d0056931c4d14015a0801a590034a200293400d24800a450034831c0576370aac1014d8da2931ac5160a0a080185a0030b31a815800c2880184d0030940021240042446a04600308a0021055a00f0018120032a800a532330a200093401602800714000e2f001c5d8d06ba00ad66289aa802b510014ba0069640052a801a51003492006906338aec1815981a2ab194546320a6c631450030ba00216400c2a80085100309200610400c16801825 13 8191 5 31 11 2047 23 8388607
def cc_3_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xd309a6034c06882d101a2034406684cc0358814eca901510292211c123014502742ce409c802f145c048c59180210438146810b0405220a000c10003 0x127052a4c0a300092600124b274d224e11e49a2509324712604b000c28000a3c0016bd29cd48015a5000b4994c690002d18005a0ca325a9404ac00a93801521000a3e93e47b2788f00051a800a329362b525c558014a500294600127d2584f40049700092d00309400a1180041f00183d00305200608400c0c8018110058be00b16c0162b802c530016be002d78005add1135a0016ae002d58005a9d0d35200169e002d38005a5802b4a001693430d20005a3800b4600168600ad08005a0d0b3400014be00296e8292d000a570014ac00294c00527800a4b00549400291c00523000a4300147e0028f80051ecff15f9f62b73b455e6f8a980294f00529600a51c014a180093f00127d3404f66109e00093b0012720024dc0049a8009330012652cc4c65409800092f0012560024a40049380092392a24200617c00c2d8018570030a600613c00c2580184a00308e00a11800c2180083f00107c0060f40041780082e0010560020a40041180082200304200607c00c0d8018170030271040d000da40019589262a915817000c2c4920540030a000a1322602244b0448a80690ec0d000da8000b6c9206c123c5b000cb000294c91c0d80061a2288320018600050991281121a81a0019589182a91c01b23203241005c0030b122c15000c2846104c8680880020415d09e2b812c0032411801721982a41c03c8100690600b000c144890240030410c81324382246f05c8bc0990c01106601a41b02c8ba0790bc0d2191ae002b500014b801817243236002c600016d9214d82420b600196057225920c1b000c3440d0640030c11b81723182a45c04c85c0890680b20381248104c8580891681321582200c034 15 32767 7 127 11 2047 23 8388607
def cc_3_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e022068802200821a04181020407c15f0076193a84e013804e013804e012064801200480108614b84c1092824009001c207001420110001 0x97ed700175000197257a5097c17000c500059325e2449568f0005240030a25d8240015225bb5c005d401825000154000c500055325a9443244f000534003060a2014005d280074698297a6025a97a95a5d2520059380164a005918016420018f80063a0018d80063297257a5c15a96c55a5a1520055380154a005518015420014f80053a0014d8005320014b80052d003128014460010f8004320030b400c2900309400c2100307400c1900305400c11960d700175000197257a5095c17000c50005532561449564f00053400306255014005d3c0174b005d1c0174300193c0064b00191c006430018fc0063b0058e8006370018d80063396453e5894b95a51e549430054fc0153b0054dc015330014bc0052b00149c0052300313c00c4b00311c00c430030fc00c3b0030e800c370050d800c330010bc0042e0010ac0042700108c0042200307c00c1b00305c00c139344d252a4a9429180163a0058da4e94a9325180052e0014b400c2900308652b489488f00164c0031000175094494250a3800314000534 14 16383 6 63 10 1023 22 4194303
def cc_3_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x880a200821a0807c19ec17a05dc37605d807115c407101ac641a90403d10f403d00f403718dc03700dc03118bc22f00b4201b00400004000 0x4068d24e120005d226eb44324920005440031205b8440059326da440608f0006340030a0ab02400157000634988920006440015124e1309aad70017509909400055c0031400154c9a65126613c0014d000c189a40526f35a001d5a6e25e9b496a6ca569b09480164e005928016460059080063e93e8f40063a0018d8006350018d0006329ae57a6b15a9a855a689520055380154a005518015420014f80053a0014e4005360014ca4f93193c4c00052600149400c2d0030a400c2500308400c1d00306400c15003044005460015164e12a99e4980174899ad126624800191000c489961100154c9925126413c0014d000c1898e0524e2580019526213c0014d00174f005d2c01747005d0c0064f00192e6724a00191c0064600190c0063f0018ec006370018ce6514f98c52e6294798650c0153f0054ec015370054cc0052f93c4b40052b00149c0052500148c00c4f00312c00c4700310c00c3f0030ec00c370030cc0042f0010ac0042700108c00c1f00306c00c1700304c00524 14 16383 6 63 10 1023 22 4194303
def cc_3_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xd07a0329dabb415928350092f2421b430860fd1f83f0768b3d3326040c800e21c02ea5c0b81342604c07280e 0x1294900004a449d1400014692904c0004964fe4589fa8a1358932601204a32309f8298002520004a24b814000127126c4c27d1a44f73409aa2792fc4c27b924002a400604612884c0004900018200016b93ccd400152e4f72509422613c017000c28000b5c9e46a13d4970015284ef05c0030a13ccd22791a04c813c95e2605589627811c4ef23097c0413e51b001630000b6c9b46d0002d927c1b04f63489e86800029b2789304d413c97a261280482770360018609ca2980025127389e002934003031388052720a60009440052793ac4d000c0c4e10149ce6913a4d026989e4bc1309ce49000a900c911800092c003041394d22721a04cc13c956261388d22709a04d213c9762605100c27622c4ea4509a24992e8900014ae4e81549cc298002520004a24b41409c62780024d000c0c4e0014 11 2047 4 15 11 2047 23 8388607
def cc_3_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xa100a100a1009e069e009a879a8099038c1a66cb668064846480569c568056805405459d2fac18ae18011604160016001483079a07010602060006000502000a 0x28e1ae002b500014b80c09400302e001850005299468510c909e0009340012480060600580a002b500012a00061428f12f51d25aa364ad46494801527002a4a00548c00a9080051f000a3a00146c0028ca8c0ad51715600529c00a5080049d00093600125c0024b400c1680182900304a00608400c0c8018110058be00b16c0162b802c530016be002d6c005ab800b5300169e002d2c005a3800b43a744bf4e096e9992bd2e25300549e00a92c01523802a4300147e0028ec0051b800a330032be00656c00cab80195300329e00652c00ca500194700528c00650c0049f80093e00327a0024dc0049a8009330012640064bc00c9580192700324600217e9502f00085b0010b400215e9382b0008530010a400213c0142700084b00109400211c014230008430010840020dc0041b00083500105f47c0b80041580082a00104f4580980041180082200103e0060780040e80294ca282886484f000c0c000b5d0016aa00ad28005a3000a560014aa00a93801525002a460054840028f80051d000a360014653684b689894d1212597024200617400c2a80184a00508c0020f80041900182d00305200609400c10d0f2480054800c08c0f18160018200016bb428d68005ab000b550014bc00297401527002a4a00548c00a9080051f50a23d0014740028d80051a800a340014640024e653898cd812da202534384965a09080185d0030aa0060b400c14801825003042002d3c005a5d0934a00168e002d18005a1802a4f00549600a91c01521800a3f0014760028dc00519d0314f9fc2973d851e760a180093f0012760024e40049b80093394c26200a4bc0149580292700524600613c00c258018470030860020fc0041d8008370010660060bc00c1580182700304600607c00c0d801817003026002d3c005a5800b4700168600a93c01525802a470054860028fc0151e800a3b00146e0028d400519d0214f9fa2973d051e750a180093f0012760024dc0049980292f00525600a49c0149180184f00309600611c00c2180083f00107c0020ec0041b8008330010640060bc00c1580182a00304e00a09800c1180181f00303600605c00c09800a3400148c00291683894c9d121a0e69080c4f000c0c000b5ea146a400ad28005a4d0934800168c002d040052b000a5500549400a9180051f50823d00127d3784f66709e0009350012654184a64d89080184a00508c0020f800c1e801829003042002482809a4000b44a026913104f0005ae5043580016a9360d42819a4502340a004b00029526b89e4c1130 16 65535 7 127 11 2047 23 8388607
def cc_3_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xff09c07e2eac58087090e02043408081010201fc1398c7300e601cc038826714ce019c030864b2c9601241169c2c02520ca00940026044c008030020 0x2972a08a853f04400304800717800e2e802b590056a20069780052e800a55a904a551c92800d2354623a00346c006578004ae80095c0012ab51454800ca700194d00328b51450aa189d00193600325c0064b55f02cd420510030534f80845b00e801815b2a8be00b16ec922b802c530016be006d6ec71ad000b570036ac006d4c005a7801b4bb16694002d1c00da3001b430034be00697800d2dd8325a0034ae00695800d29d7b25200349e00693800d25d6c24a00348e00691800d21802a4200347e0068f800d1ed6815facc2b758455eae0a980294faae29754c51c014a180193f0012760064e40049b801933a922620064bca689680192b00325200649c00c9280192364424200617c00c2d80185a0030af4f415800c2980184f00509c00612c00c238018430030840020ec0041d00183900106e0020d800c1980183100104e0020980041280181f57603c00606c00c0b8018130030254781700042c53b0540010a14980f28c01a52302c0010514e40900041003025000c0b94dd1b001630000b6ca6c6c14d45b000cb053406c0010d146c1900043052502ca2e0486484f00580a002a5ca644a94c493000522001928a602494800b00041452f0240010414b0d70015a8000a5c0604a001817000c28000c5e0018ba00ad34015a4802b450056820029740052a800a4d00149200291400520d1e14da5a2934ac516900a08018590030a200613400c248018450030826484f00580a000c5e0018ba00ad74015ac802b550056a20029740052c800a550014a200293400522d2915da462b346c556940a880185d0030b200615400c288018490030820060e80141b00082e00305a002094004110009240056a000297000c280009480604a0018170014a65211443242780024d000c0c00b014a4c4b549495801527002a420014740028da920af52315aa442ad480548014a700294a00528c00a5080049f00093a00126c0024c80049700092d00309400a1180041f00183d00106a0020c800c1480182100303a00606400c0a801811 15 32767 7 127 11 2047 23 8388607
def cc_3_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xce06606e156c1b215902c0330c960cb025030888013c11d04dc36c0b505a02c436008a985002020e086043000c30408104080001 0x20a0014ae560154abe298002512af09e001938003268ca04c000c0c55d0140030300064d000c0c000828ab68b1568d60015a8000948a982815644f000c9c00193464e26000a17000c0c558014003468002510005ae5563500034b854096000d2a555250aa80b8006140e909a0018200054805904d000c20001820003468006080015a8001a5c0030a00064d29f8220019340012800061000141e0009200036bd548d4aa89a5001b46aa04b553c95801527002a421cc47a0068e800d1b001a35a9c2b553455aa60a554b1461cc27a0064e800c9b0019350032680024b80049680185aa7c0ac00a13800c2100083600106aafc0b800c1480182200304200608000c0d001819a9402c0060440052e0019240056a0002570015a800295ca882995044c2a0022540030 13 8191 6 63 11 2047 23 8388607
def cc_3_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207513a03796b61d90ac81640b20521e9014809e1cf027813429a04a0d3c69814c02504e9074022611008024001e08138080001 0x57e2480054807488c0f181600092cb046b4006d5800d2f001a5d00549d5c092ac0923002a4200347d6008f400c9cd521312a625b5fc4a6be892b281210030b551415abe01300182558603c00604800d2e57824c0030a11408d000c20578354003689140922bb8a4576144a880a800a1122a11e574128ae62480028d000c20001a482c846000a0b00162d57a456af26b4006d58005a6800b45aea4bd5c896ab892b57025200348c00691400d1f56f23dab429200a50400c9cd511312a025b5b84a6b6892b271210030b550c1580142700184900308400610400c2000083a00106c00a09800c12ac201e0030240068d0004a656b3580016a8006972b512c001a542a64a0006162b482a55024025e478cb88c0004a454e140ace2780064e000c9a32b130582058af807000c08001a340012a95951b001630000b6cac86c00069b0aa934001a64ac64c153c4c08389632d120ac40d80061816000e001a34 13 8191 6 63 11 2047 23 8388607
def cc_3_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xe901c41f8807081c930ef49d80bb007502da21b4036016018bc097802f003f3e7c04f408ba616022c005010a00140028004810110010202000008000 0x294c3262896784f00049a00192400303002c05000ca85a225eb424b567c95ace929002a4e00549400a91801521001a3e0014740028d800d1959c15ab362ac00a538014a100192e00325a0060b400c1480182500304200606400c08802c5f0058b600b15c01629801b5f0036b6006d5c00da9801b4f003696006d2400da3801b430036838d497f1992de2d257c4e4a600a93c01525802a470054860068fc00d1d801a3700346600657c00cad8019570032a600653c00ca680194b00329400651c014a3001945bfa2880064fc00c9f00193b00326e0064cc00c9900192f00325600649c00c9180185fbee0bc00616c00c2d001857bd00ac00614c00c2900184f00509c00613400c1f80183e00307b7740f000c1d80083a00306e0020d800c1adb60340030660060c800c17da302e0030560060a800c13d9a02600304600608800c0f80181e00303a0068d0004a65983580016a8006972cb92c001a54ae04a0006162cb02a000954b186d0002d92c69a4001a6cae44d0006992ca13057a24800548164c1b000c3000284c00308000a0f000daf001b5d0036ab608d4abc9a5001b460014ac002956c6125591246b0447a0068e800d1b001a350034685684f400c9ad90129a9c24200616aa382b00284e0030840020d80041a80182a00305363c09800c10ac501e00302400614000d1a002c5ab1a8ad628d6800dab001b4e00369a006d14015a158c25a0054ac00291800522802a3d0034740068d800d1a801a34ab629200a50400c9cb2f13100525353048400c2d54605600509c00612400c210018410030800020d80041a80182a00305200a09800c10ac401e00302400a8d00051a585034b0a2780024b2c51a5001b460034ac0069540152757224ab1248c00a90800d1f58823d2aa25b61c4a6c3092b2b121b0804c00609400d1a000a34 15 32767 7 127 11 2047 23 8388607
def cc_3_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f027429d026c29a066809905f5c4acd202450d10143050c03e14f803818e003800dc13700dc03700d813504d4027381a106001800600006 0x2df128001492de02c001092dc820b724d2e923fba28eee6a37b928cc0053f0014ec005370014cc0052f0014ac0052900149c00523001486e403fb8e0eee1837b7e0cede82fb760aedd027b7008c0041f0010780041b00105c004130010480174f005d2c01747005d0c0064f00192c0064700190c0063f0018ec006390018dc006330018c6ee14fbb652eeb947ba650c0153f0054ec015370054cc0052f0014b80052b00149c0052300148800c4f00312c00c4700310c00c3f0030f400c3b0030e800c370050d800c35b6e0d000c330010bc0042e0010ac0042700108c0042200307c00c1b00305c00c13003492d6844005d4000c50b560d000d48b5011018b5c001972d8a5000c172d3834005530c9944b5e4f00053400306005814b589000054c00149000e390038c6d694ab5651ad513eb524cad404ab4e11ad303eb4a0c80042a00109800c1e00307400f49003d06daa5ab689580164e00590ad995eb6456ad8156b5c5480154e0055280154600550800d3e0014e8005360034c800d2e0034b400c4d00312801446003116d20440030f800c320030a400c2100307400c1900305400c11062d7001750001972d025000c17000c50 14 16383 6 63 10 1023 22 4194303
def cc_3_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c326a1282901460a2050826873209804b8240720010008004002000c10600300180081040020010008004001040800400200004 0x5532f0944bc04f000d34003062ef814005d3c0174b005d1c0174300393c00e4b00391c00e430038fc00e3b0038dc00e33bce53ef314bbc451eef1430054fc0153b0054dc015330034bc00d2b00349c00d2300313c00c4b00311c00c430030fc00c3b0030dc00c330030bc00c2b00309c00c2300307c00c1b00305c00c13b900d2e3844b8c0f2e2034b8c932ed35c005d400065cbb2942ec05c003142e1834b820d2e0034b820d00154cbac512ea93c0014d2df844003062ea014001532e8140b9e132e7040b984a000524b960a2e5024b8c932e2a40001532e2140b840f2e0834b800b000424 13 8191 6 63 10 1023 22 4194303
def cc_3_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x9721972640588261058405b190d843010c03d18f013a08e803904e403900e013608d8035049ce06841800600180060018000180000000000 0x17c492b00123001a3e00347a0024b400492dff029b4a043894d3f121a5e1f347c3468600693c00d25801a470034860068fc00d1d801a3900346e0068cc00d18e1814fc2e29784451f058a1e0813fc0a27780c4df0089980192f00325600649c00c9180184f00309600612800c23de90460030860060feff01f00183d00305e0060b400c1580082a00304e00209800c12db702400304600607ed200f00181b00302e00604c00c09001c540056a000614000cae03135c0056a0002972fc92800605c0030a000717800e2e802b590056a200ad34015a4802b4500568200293400d24800a450034837f0576fd8aada214dbf42937e0516d70a08018590030a200613400c24801845003082006550c98a25f513c0012697b01100580a5eb0340038a17a80d0004925ee02400308800209000da0001b4e00369b7c4926f8120def239bda462002534004a28019290032436a0126f6020deb03dbd406a00717800e2e802b5d0056b200ad54015a8802b4900568200297400d2c800a550034a20068e400d18df615db642b367c556fa0a8df314dbe428a00617400c2c8018550030a200612400c2080183d00307400a0d800c1ade903400305c00608af29ae002b500034b9790942f182e001850 14 16383 6 63 11 2047 23 8388607
def cc_3_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a110618c12730e41aa314602b89702d15828e510a11420804f89873005c48b1011e22d0580830e209408801 0x30f024b96092f7044b940530ea380038d30e138c364d2f68540030e2f8034b92092f58540031230c844b90092e3834b5a0b2d401c003042e3024b8a092d601cc280900054cc2cd730ab5000397309a50c2417000c50bd4112e1824b56072e1024b82093070240010930814cc1e5130693c0034d2df83400306306014c1409304a380038d000c38b4c0d2de824b54072de0240010930393c0034d2dd834c0c05301130c08132dd024b7209301244b700d2d482cb4a07000c1000153000424 11 2047 4 15 10 1023 22 4194303
def cc_3_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd09ba03681ed00d903aa12d502fd65e02aa25540260949069005141a1033d0a5844a4194012506440c742880d10001c08282048108020e041808006 0x64225c0034699044a31f828002b50c7a0b80060f000da0002b50c762a000a1431d022001c5e0038bb93cd78015ace503520056a200ad43279a764e349c94685924d072412f002a59c8e4a400a9440152864624ac8a48c0068f800d1e80095d0012ab50c4e72209880192d00324ab2c16721828e3e03d17006b8f00a71c810f7145fed08bdd9516fb022d75c457e888adcf514f9022971c35f0056b7c50d6b881abf043560056a6006d3c00da7001b4d0034bfbfc96c00d2bef825300349e0029377b925d6c24900348e0029177b121eeb24100347e0068f40151d801a3700346a00a8cf728afee115bdb62afb5454f698a7eba14dd6c296d6c5275a8a3960145d64287a945040149fea113bd1e273a2c4dc01499e7f131cec25e0064ac00c93e6a123ccc0be00616f2b82d651057c700ac00614c0142780284e00509a00a0fc0141f00183b0030720060cc01419001831bfa0600060bc00c1580282a00304e00a09800c11ade01f58c03c00606c5180b8018130a20258640d30c0a25fc06cbe60c968817000c2c6360540030a179c0f2ee01a617154bcc09976c112da81e59c034b640580060a31a012001820c2c2997940f2ed01a614034c262897900f31881a61635cbc6059760090189ae000a5cbc84a00181730901a63246c0058c0006db3181b062f16c0032c184451317036001868b3e0c8006182fd82e5f2054bc407975c0d2da01659b024c1e2897840f2eb01a60e034c1a2897800f31581a60f144bbe0797500d0c98a25e013c0012698301100580a002a5cc584a98a893000d2260b1540032518a4492ef0265d3044b5c0580060a314012001820c4c089748092f782a5f103c003061744092e80125cf014b9c04800253000d2e623250c442b98845431002e5cd024 15 32767 7 127 11 2047 23 8388607
def cc_3_50 : Nat → List (Nat × Nat) := unpackCursorV4 0x9238e28c18828618608224db4c04444214203e228b2802612602602602601e41e01c11a11621030a3043040021020001 0x368997c8e32c81a00194c003030006040015a8002a500034719641300141e66545ecc48a5984d6b301ab001b4e00369a00692400d20801a3d00346b9785346c0a2e5d139cb826396c15800c2ae5a04e00309a00a0f800c1c8018320030620060c000415000826cb003c0060480052e4542502e02b8074540005ae000b480030919591b0016346554640058c195116329a2865236c0056c000616000c1c0018300056b993497000d1a64c128c9604800ad7000c92002b500034a000714000d28002a400056a000297000c9a63f14cc7626000a0c320020640128 12 4095 5 31 11 2047 23 8388607
def cc_3_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xa64a60a229c398296196092274f7216c36a16816806806046005655604c52b12a028124210a0e10e00e0064041002000 0x248d0014a0001840003020024900004a6001a442c847800a09000da000184000126800a50001498000b5ccfc6a19f4970a812c67c254cf64a000a9333d12267915ccf02a000a50000c20001828cee0480060400051a66e1440012499b0050b211c000940ce22b99c055000ca2002814003680002503370980018400050480068d3360a0002840005060002042a89ac000b540036899d49733a128002a40ce62b8c9c563390aa66f1500052999b451000c200028340030400060633580a000b540016a000614334a34668460cac8b800b1632aa2a002c500056b199cd532d82a001830c9a088006d133211c6631340050680060c000da8001850 12 4095 5 31 11 2047 23 8388607
def cc_3_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xd406a033098c3c606303103880c405f0ef81742b80db06d02e226e0b701a84aca5602a05500a804c226011868c04019f04e8401d 0x34f9a469e244d3a28800a110004a2002834003031a64d434b1a40ed14400508800653000c0c0018580050680060735022f69c452ab4693a6cd074d12d698256d2e49da5493479922e94242d262b5a4855800ca723714d0032983cc51400ca100093a00126c00a4b801496e5d05ac780ac00a1380142680283a00506cb340b82a01169101a0030320060634800b001811001498002d2000d2400845c0038b029d15000e2868035cd1c299a345034602e001850005061a28513441a4687244d0628800a113429a4001944005089a0cd4000c2863a04400307000653000c0c68945ed0c8a400ad24015a0e8424d1d848a00a8f80151900295ad042ada04538014a680093a00126da004b801496e5c05ac720ac00a1380142680283a00506cb300b82981100281e00303200a04800c08801810 13 8191 6 63 11 2047 23 8388607
def cc_3_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f022c48b021c45bb164259015834e2120648011823c28ec13b00ec03b00dc43700dc03700c853200ac72b0045a11003c20c0c04b0004000 0x1b005109889a6bf12cd7c02800a9311c9226bc128005249b4916b67a2b6ce35ed986b5b2cd5b649a9002b4ed0869a006d2800da323834500368800ad080051eec823ad8e473b0c8e36111b000a350014699ec8c7608af6bd152d48295a54527470a36841412ca26c29c4d73c897675122cbc0b58f81580141e85503a003073aec0d80141a802834003062b3c0797100e8a50150aa025ad04d35c0966b814c6c028181c0c35c92e35f25014e2a8b7c5135b89e001934c0a081a880500422e0a635c2ca299acc5034602e603030d682998080c1af92c6b3254d2849058c57000ca4002940c02080b380b00140e0018106dc289ac09135791e01d124d5c04800ad400052e6aa25003a2a0006140014a6001944d502780024d00d096001818005029ac497b569296a324ad1a48d9e08fb3a1196ac15ed562b5aa455b538a900294e003294006518014a16a613e0012740024db3789900812e6be25ab840b45201280281d00303200a05400c088009246ba048d7450000420001830d484b9a8c9400152000195c0102b029c55000ca800284c0050800060635100a1d3144 14 16383 6 63 11 2047 23 8388607
def cc_3_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xc858c70952f9e734a4a463848d75a0a8c4a694120a043c4780c31712e04946a8d01a03406084802600400000 0xda4001848c2606000ad600152c6e046cd988d05b91936fa306de36c0056c00069b36e93036d148212289a604e36e036001860c22060b48070015a061004000306007450307818001b40d80279ac04c000c206bf14cd5e2818340c35f0a66ae14000508000a0c35e92e6ad250db42b8d9c5636c8aa6a7150005299b605136b89e001934c160800060636b00a60903002c6b800ad3000da26d4238003469ae4560b28aa697148c100800060e00141a2d101c47c689b18920014226c5238da26b9b108e3680a8002834005690006120015a6001b44d9a4700028d000c1c0028342e02b8006d136511c000a3421426800a0d3429a623a3440014681580e35e01a6c5140d8c695b10d1b4b09ce85131cbe0959041196800f0560122c84980068d001412170244 11 2047 4 15 11 2047 23 8388607
def cc_3_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x940250094024438f0a342822de886e31ac369099c2650990164019005f157815c08af12b00ac0280c982240864b190050514001cd0604006 0x8a8481bf45337e0a0001b4000308000a50001498000b5cde86a1bf8972b812c6fb254ddc4a000a9337d122001840003051be409000e2e001b5cade6a000295000d2200285c00308000a09000e2e56f3580036a8006d100052e000a4c00348800a17000c2000283400105000a090005ae0018500050491508d000c20000b48001090006910014124542500034891408f3780946ef1240050480244f0005200008200058b5bd515800daf6f435200169a00ad2800da3000b45de64bdbc896b7892b6ee25200149c00293400d25001a4600348a00691000521001a3eade47ba6c524014a0e7e13d00326b9ec4b776894eec125cde24200616b2202b00284e00309200610800c2080184000307a0020e80041b00183500305a0020a80041480282600304a00a09000410ad501e0030240029737492817015c0036a0006140015a0002a402e68b9ba91637422a6c94500056b1b9cd53608a66b11400030b1b981530c018001b44dc84700028d00d09c0028346de4b04c09534d1246e315c6d42b1b88553558a869314800528185c1016a0162cb01c0030218580c0015a069914821426985410000c182d301c 14 16383 6 63 11 2047 23 8388607
def cc_3_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa0fb0b895c01e007003609a82d20e70a6372c19604909f16f807a0bd01e80f407a03911c80d836a0b404a404c1260100c68600d 0x5aa000b40003481c7d1a38f23065645c0038b195515000e287173540030b1c741500141870c344003689c688e38c89a0028340036a000614000c1c23e14c003031c6d17b8c2297173560056abc58d38015a6802a490054820028f40051aed214d2d428bc544e401498e6105ac8c0ac00a1380142680283e00307200a0c800c1880183000505400a0996c00f0590120016b8002d6000d2c65646c0038d195519000e30713458e248a000ad638883600186000507800a0c000dae70c35ce16471c284d00141a6d024c0b004000604000e2e0028240058bc00b177871af001b59e1e6a4006d4400da870e34ee1a693c24d0b841a0800a5d0014ab5e88e77a918e93159e0e2a3b3c4f4b409af0605e0030b3c1414800c28801850cc00959141180141f00283d00505400a0996b00f0570128a0470006d0000c2000282400346800a500014985793580016a8006d138192e572258e044a9bc89400152670124400308000a0d000c14700024 13 8191 6 63 11 2047 23 8388607
def cc_3_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0e73b303806c00591ec81448982cc026013008e2c7023811c08e0470200ee867403a01d00e806443201900c806402c18058000 0x30d81873c56ce84ac9c21193a09ae002b4c003689d008e000d1a73f138e7c2699241930d020001838005068002d539d11c001a34e6a271cbc4d000c1c725034e34699ce8d100051a734138e5c2699900e39201a71a34ae1668da7c4e744098e6404ac9808cb700782e009001a448a0479ccc4a396892002824e6a689cd08e39991a10a134e46069c649339792201a23ce5c251cb449331814722024005681a78523438a00018305b603816c0438c9a570a346e54473ca48c73182564b046e5005dc9c08801526725244e4825000a49391814722024e3c8bbc6116b84a2b712455cac6bdcf0d74015a771834d003694006d1b9d9a2801b440056840028f79c91d738239e6e471cd88d80051a800a34ddc463a70527430a0ec913de64275cc44e79809c72c136e5626bc984d353898e6805dcc40b592815b2982a80283dcc40740060e79081b0028350050680060c56c80f05a012 13 8191 6 63 11 2047 23 8388607
def cc_3_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d07055e1b0760291d2090b2024048090108e1042084108210385700e01c0380646c803b06008210010801 0xc440418840c32b23675b458e848a1948db000d3675f260ebc2d9d745838883661f0300016b8002d73ab92874e1508a88b9d4c573a68a875735c0014b9d48573a60a874805c03a8b9d4c573a90a874e35ce9a4b9d30940b80ae74705c0018b9d20543a382875b45ee828bbd68d7bac9aef5825e0014ba002972b912c800a55eac4a5d54947aa12875115eea02bbd3c571b50ac96e155e962a5d28547a48a874605ee8a0bbd0cd730e81861c030 11 2047 5 31 11 2047 23 8388607
def cc_3_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf0d9e032436401c8018a0f1406182c30186030414fa24ea290191c0a38047008e011c0218442028400b0b1581250c36286c00d8017082e0004b0001 0xcd35c0056a0002973bf92800605c0030a000a530b48a277d13c0012680064900580a001810ef44a000654000c28000940003081dd8543ba82878125ef004b5df895bbe129002a4e2ba49429c91801521001a3e0014740028d800d1977b15aef22adde052bbb8a300193e0032640064b800c9680185aee80acb940b800c1680182900304a00608800c108018205ca03c00606400c09001811003021ecd17c0162dfb14570058a6006d7c00dad801b570036a6006d3c00da5801b4900368e006d0c00da0fae25ff584b7e9c95fd1129802a4ff40497e7891c01521801a3f0034760068dc00d1980195f0032b600656800cabf9b1560032a600653c014a700194d00328e00651400ca180194200327e0064ec00c9d00193700326c0064cc00c97ae312e00325600649c00c918019220030bfe5017800c2d80185a0030afe3c15800c2980185200308fe3811800c2280183f00307c0060ec0041d00183700106c0060cc00c1900182ff0405c0060ac00c15001827ee604c00608c00c1100181f00303c006077b3a3473c460caa8a999cd538e82a6250300016b874cd300052676c2403f6098002d33b322f73c45de366b5c38d5bb81a376f34500149bdb892400522d702412e629bdb4527b58a2b67141d40273a244c73282d64f056ed408dda41156e80f05d012e866a8006d122811c000a340342704284d00141a76756ceb6ac9c35193b31ae001b480056819381931202000283c00306000a533b189e000934003031c7d17789a2ae55356eb66aa00ad3800da5001b460056840028f7b211c800a35de4463b304f7b109cf61135d562639a41772a02a80283d00307200a0d400c18e23030 15 32767 7 127 11 2047 23 8388607
def cc_3_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5268c2a3023d48e063808e0238089162016b75ac06a05a80680939a2d84b012c00b00290ca0128009c1270094225007c601780010000000 0x152079f15c0032a001c17000c2c0a70540030a1e200b3bb812775024eec02800717800e2e802b590056a20029740052a801a39003462ba4567ce8a8f9c05e0030bbe5413800c2165b03600306a0060b800c1100181aee802c003150e99ae002b500014b9e5c9400302e001b5c0038bc007177cd1aef99355cac69a00ad27b79a2802b4100149a00692400522801a41f0229be60527cb0a2f831410030b4006167ca82b00185100309a00612800c24801848f2a08c00611400c20ae601e003024003140014a600b0140038bc007177ac9ae802b59caa6aa00ad47c99a6f923450014ba0069640052a801a510034720068c7c88aef86159efc2abe4054400c2e8018590030aa00614400c2480184100307a0060d72b22f74145acaa8add99148015ad71735600369c006d3400526801a4900148a00690400d1e801a352c629a020524538a2816141d0027200a4c400c2d65b05600509c0061340141f0018390030640060c400c1800182a00304c01007800c09001924f186b9e2c94000c2800092400329000ad400302e00294c01a289e104f00049a001818016028006d2400da0f8d25af144ade2492bc4123001a3e003465e1c57bc30ad785156f062a400a538040a50071460052840064f80049d0009360032640064b800c9680184d00308a0060a400c1080181d00303200605400c08801848 14 16383 6 63 11 2047 23 8388607
def cc_3_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xae455c02b40d680a5114a0294052019b129545280210842007224e401c80330c6404a44938225044a008c10b0d15022a005400982091412000048000 0xf948bdf2516be3a2b7c54520056b5f0cd5bdf9a7002b4d00369200ad14015a1001b4100368000293401524800a45005483f0856be00ab00294e00529a00a4fbdf89c80293200526200a4c0014970029222c209a006124538228018415dc03a2a40540062a002c58f7a8a9ef0db3dd9b265635c0056b1d14d50015a8000c50f728d800b183b49b6002b68caa6c800ad83dc1ae7b7354cb606800b17c0162d802c5a0058affd115801629802b5ffde6bc00ad6c015ad002b57fd86ac00ad4c015a9001b4f00369c006d3400d2f802a5b0034ae00a94c00d27801a4d00549600691c00d22802a4300347e0028f40151d802a3900346e0028d401519802a31fd22bff9c56ff10abfdd15300529e00a52fea8a480294700528600a5040149f80293d005277f2c4e40149bfbe13500526600a4c40149780192b00324e00a48fdd02f80185bf6c0ae00614c00c2580284a00309200a11c0142300184300308200a0dc0141b78e03500305e00a0b800c1580182700304600a0897600f80181b15002e00604c00cac7b4154f340d9e4c1932b02e001858eb20a8006143d90b6001960ede0d80061a32a832001860f320b9e481538b822001958f602a9e0417000c2c7af0540030a00060417589e2e912c003241e340f3bd81a78602c003051eb409000c100cd044f18059e2c0b3bd012002b5000c0b9ead1b001630001b6cf546c1ea45b000cb02ea12cf500d80061a3bf032001860f14059de40900682600294c01602800a973d312a7a524c0034880064a3d209278302c003051e8c09000c10001928f42249a00153c481e7780340100580060a0ae812001820 15 32767 7 127 11 2047 23 8388607
def cc_3_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xc61b2ab01b00b00b00b00ae1ac18167e17e07e07837617607227206662be2812802801c61c01061000c20a10a0043002 0x2f007000a573f08aa00294cf98291f80510014a07df13c003268006063ef00a7d8144fb06b800a4b3ee22f002c5200569200ad07ed92d7da25600549befc917ec8ad7d715600528df585140049d00093600525c00a4b40142368004500507c00a0c800c0c80181100524800ad43e99287d205c0052900c4d7000c2800194c326289f344f00049a0018182f0029f5096be892b002a4e00548400a8f8015197d015ef9e2b5f3855be60a900194e00529400a51800ca100293e0012740024d80149900292e00525a00a1280142300283e005064bbc0b45501280801d0030322ac05400c08801b480626b8006d400052e7c82502de0b8006140c99a27c623800146800a4d000c1c0b90344cc6a1f1054001498002b500054a1f0454000ca600292c 12 4095 5 31 11 2047 23 8388607
def cc_3_63 : Nat → List (Nat × Nat) := unpackCursorV4 0x818081808082808080807e8468ac3d573d003c0232143181318031802f05209d20801f82129a128012800f860f010a890a80098208820782010d010000020000 0x7fd04c001840001b4e001b4d2f40497fa04180b34f80a34b809347805343001a4f001a4b001a47001a43001a3f001a3b001a37001a3380314f80214b1131471941437ff13f7fe13b7fc1377fb13300192f00192b00192700192300184f00184b00184a0018477f904600184300183f00183b00183700183300182f00182b00182700182300181f2f201e00181b0018170018130018128c845f8c645b8c44578bd453001b5f001b5b001b57001b53001b4f001b4b001b47001b438bb25f8b925b8b32578ab2538a724f8a524b8a22478a0243001a3f001a3b001a37001a3300195f00195d00195b00195a00195789c15600195500194f00194b00194700194300193f00193b00193700193300192f2f012e00192b00192700192300192200185f89a05e00185d00184f00284e00184d89004c00184b00184a00184788104600184586904400184300184200183f00183e00183d84b03c00183b00083a00183700083600183584103400183300183200182f83402e00182d81c02c00182b00182a00182780d0260018257f802400182300182200181f00181e00181d7c4244266144002c5e002c5d7f635e002b5d7f334e002b42000a5d000a55002a39002a317d91597f515100293d7c313500185900185100283671703500282e002822001b5c03134c000a4c7f12401fb04c001840002c5e002c5d002b5a002b597f3356002b51002b4d002b4a001b49001b487f3346002b45001b41000a4d002a49000a45002a417ca14d7f21497f01457cc1417dc1390029317bc05d7b805565604d001849769045001841193144001818002c5e002c5d002b5d001b59002b55001b51002b49002b41000a5d002a59000a55002a517ee15d7cf1597c71557ed15174505d0018596550550018517bb04d7b704500283a00283600282e002822002c587eb4547ca35c002b587ea354002b50001b407db2587d42487c22447d915800295000294c7cf1487e814400294003134c0018407d31387c113416f2547d20287e646c002c607e536c002b687c7364002b60001a6c7e42607da1487d11387c01347e306c001860193344001848 16 65535 7 127 11 2047 24 16777215
def cc_3_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0078028513c19c0cb0e5812c0960451a2810058003d0de80f407418fac7803421a00d006803401a007183801810810400200004 0x83369f064d2e0c5a3c16b43001c9e00392c00723800e43001c7e0038ec0071b800e333af29e7b852e0a0a3c1194382027f03e4ee0789bc0e933001a5e0034ac00693800d2300189e00312c00623800c4300187e0030ec0061b800c3300185e0030ac00613800c2300183e00306c0060b800c13001a48003100002a4000c4880408903053205ca240b13c001a680030606300a40a238001c680034e00061c400034001a80ffa130006200131502f40b101e1403392f0cc25a02f4ac39894800b2740da4a81a48c0059080071f00063a000c6c0038ca064af40115a1132ad02a54a04ca740914a81128d0205080069f000d3a001a6c0034c800697000d2d0018b501c158bd417000c2d00185200309400611000c210018405ea0780060e97901c00183200305400609000c1100182000312203022404238001c6900e4e04289a000c38806069008110bd00e000c108014700038d00061c400034 13 8191 6 63 10 1023 23 8388607
def cc_3_65 : Nat → List (Nat × Nat) := unpackCursorV4 0x8804401f0cf807423905c80e017003704ac45402a01500a805402a00f187803c01e00f0048c24012009004801050800400008000 0x83f29907c5120f49e000d34000a490480520ed1c000e340018710420d000692000d24001a81080978f712d41425683c4a507493a0e52541c2468374840038f80071d000e36001c64020578660ad01795600a2a400553a0d8a541a946002a840034f80029d000536001a640034b800696800c2d00185200309400610800c1d00183200305400608c18238001c680344e20bc9a000c3882e069058d720ada8000e5c82a4a10521700062841394c82628904a4f00069a4120148224700038d00061c410834 13 8191 6 63 10 1023 23 8388607
def cc_3_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xee1f703b81dc0ee0701f801c00e006a1b501a80cc26603301902c806403008d2c6803401a00d005c32e01700b8050300a0000000 0xbe81617c01c0018210bad72171a8000e5c85b4a10b41700062817c81c8582990ae5105149e000d340018310ac0521511c000e340018710a60d214026000c40001e9c003d34be024c2684186769f0ccd2e195a3c30b43001c9e00392c00723800e43001c7e0038ec0071b800e3385f29f0bc52e164a3c2a94385227f0a24ee13c9bc27133001a5e0034ac00693800d2300189e00312c00625000c4784c08c00310c0061f800c3b00186e0030cc00617800c2b00184e00308c0060f97b01e00183600305c00609800c128486b8005d400032e24d2508470b800314000aa64229448442780014d00060c421814002e9e005d2c00ba3801743000c9e00192c00323800643000c7e0018ec0031b80063384a29f09252e118a3c21143002a7e0054ec00a9b801533000a5e0014ac0029380052300189e00312c00623800c4300187e0030ec0061b800c3300085e0010ac0021380042300183e00306c0060b800c13 13 8191 6 63 10 1023 23 8388607
def cc_3_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4052028053439a04d026811878c046023010068004001e08f007803a09d00e806c20ab050020210008004002001000218100002 0x62443e8442ff0585fa0700060843d35c6836a00039721e52843c05c0018a05fc0721d8a60b49448752780034d00060c43a0148724700038d00061c43883486e098003100007a7000f4d2fd0930d61061fda7c3f34b70f68ee76d0c00727800e4b001c8e00390c0071f800e3b001c6e0038ce1f0a7c3d94b87728f0e650e1c09fc3793b86d26f0d84cc00697800d2b001a4e00348c00627800c4b00189400311e1a823000c4300187e0030ec0061b800c3300185e0030ac00613800c2300183e5f60780060d800c17001826003048006244340444504700038d21909c4319340018710c40d000624430044 13 8191 6 63 10 1023 23 8388607
def cc_3_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00280088621c17159c407101c407101ac66b01ac06b019463da0e833a00e803a00d063400c042f04bc02b10a81270c9c027000660100001 0x1c5e001c5d30215989f15189e05e00185d89d05c89b04e00184d00183d00183a88203600183586a03400182e00182d84c02c00182500182200181d00181a80e0160018157f9014000b5c001c5e001c5d65634d002b4976f345002b41000a4d001a49000a45001a410ce14d0371491d114500a14100185a00185989b05600185189b04600184500501e0018127d835c002b50001a5c89725089605c00185000294c89414489313c001934001818892014002b4f002b4b002b47002b43001a4f001a4b001a47001a43001a3f001a3b001a37001a3389914f89814b89514789114300293f00293b00293700293300192f00192b00192700192300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181b001817001813000b4800184888004488e238001a3488d13888c134001838725034001b4488a238000a34002834001944887238001a3400183887103400194c001b4086e04c00184065645e002c5a002c5676645288f35e87e35a70f35688b352001b4e001b4d000a4d001a49000a45001a41001a3d001a39001a35001a3188914d83614981a14588814188613d88513988413588313100185a88205600184d00184900184500184100183d00183900183500183130001e001812880044 14 16383 6 63 11 2047 24 16777215
def cc_3_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf35fc2ec95ecac1d12a70d2c6903451a0ceeae7503799bc0d26690319974c9b04732098f0a5ce2c111287883821060708114004 0x284c72504486202c00282482e01c8060148c3348001b448c12488bf2440019488be14400285c88b05400284c00184876604400184086103c00283482d02c8050240bf04c87d03486002c8040140019588bc1540ce05c00185801005400185089904c87c04485f03c84a03484002c81902400192430702c00181030613c30212c00192089805c87b05485e04c8490443dc03c8020348ba02487a04c7d804485d03c84803482c02c11602400284c68304485c03c00283482b02c11502489704c87904485b03c49a03482a02c11402489603c87803485a02c84702482901c10501487a35c002b50000a5c85b25000195000605c30501c8b846c8b7460001b6c8b63608b516c00196030412c8b406c89504c87704485903c84603482802c11302400284c8b204485803c00283483f02c8180248b004c16904485703c84503483e02c81702489304c87504414503c8ae03483d02c81602489204c87404485603c84303482402c18c0248b125c8af2548ad24c001a440019288ac12489105c87305485504c84204483c03c81503400a02c0018281cc02400182000284c88704485403c00283483b02c81402400284c87104485302c00282482101c800014001b44854238000a340019380028348aa348001b440019488a914400285c88605400284c0018488a804400184085203c00283483a02c81302400194c00192400285c88505485104c00284483903c81203483602c0018288a60240018200d904486e03485002c7fd014001b400019408a415c0019508a305c00185881a05400185000284c88404484f03c00283483802c81102400194400192400285c88305484e04c00284483703c81003400282c0018288a102400182086b04484d03c80f024026014 13 8191 5 31 11 2047 24 16777215
def cc_3_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8016812d005804b0015e06b01d600aa05383a6024c0098012c0a5804a8195012806402408f329e5c1088610811a0e320448386060c000c181800006 0x8de35c002b500cc25000095000195400294c8dc14414401454002c001c508d914053f02c8d7250144050000b6c8e23608e126c8e02608df16c32b1688dd1648db1608da15c8d815453e03c0018280018188d6014001d6c001c5c0018580018508cd1440018448ce0408ce140001c508d025c8cf1508cd040001c5e001c5d001b5e001b5d000b5c001b4e001b4d64f23d8d32358d21395451313100598d10510c103d8cc035001c5f001c5e001c5d96935f96435d96235b002b5995e357744355958353002b5195634f95334b95034794b343001a5f000a5d94a25b583259001a57000a55949253942251001a4f93f24b001a4793e243001a3f93b23b001a3793123393015f92d15d92b15b3a51599271571ac15592215391e15191c14f91814b90c1479071438fd13f8f713b8f31378e91338e312f00192b0019278d51238d405f8cb05e89a05d8d404f8cb04e00184b00184900184389c0420018417b603f00183b79b03a65103763803600183300182f53d02e00182b00182700182347202230801f00181b27d01a0c50170ad01600181364d04c88003486802c80c0140019588c915465605c00185800285400185000284c88f04486703c00283483302c80b024001b4400285c87e0548c704486603c00283483202c80a024001b508c506c00284c70f04486503c00283483102c80902400284c88e04445003c00283483002c80802400284c88d04486403c00283401a02c8c202400284c88c0448c003c10a03486302c002824 15 32767 7 127 11 2047 24 16777215
def cc_3_71 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e4f69e0bb1742e45c0af95e0bc170a86500a01312604c0891102023c4474808f11e0384700590640c001800 0x2a508ff05090636c002b68905364002b60904238001a3490216c9001600018388fe0340cd14463d0340cd35c1780141780508fc46c002c608fb16c36a1688fa1648f916063c0440018188f80140b90348f646c8f546816e4648f44600018480b804401d12463b044002b50000a5c8ee25001d150001c5063a034002b500028508f246c002c608f126c8f02608ef16c0029688ed1640029608ec15c8eb1546390440018188ea0140b704400095c0009448e826c1552688e72648e62608e516c8e41600b602c0018200018180cc1348d70148d915400092454103c 11 2047 4 15 11 2047 24 16777215
def cc_3_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xea5e41d83d80d02cc1a89a80a029829809808c38c08c07c47c074240d3c13c03c03c02071c1181102100082080002000 0x91a25a90f25690024e8f02428e423e8e023203215e00195a00195619115200294e8f914a92114600294292013e00093a0009368db13200f12e3a712d8d105e89f05279d04a64304654203e47403230b02d27f02a0b20260c602500a01d27f01a00181991f0160ca0150c201400181100b01491d46c0c104c0018400009240b101400085091b26c91a26000196c00f1680cb1640019600b002400181891901491415c91115091315c910150000b5c91425091315091135091025090e05c0af014000c5890e04000f56c001d680cb564001d6091736c916360001a6c91526091215c90f15090d06c0018600ae01400184090b16c90a14c90914490813c0019340018180c401400184017015c90315c9011501702449031289012388ff034 12 4095 6 63 11 2047 24 16777215
def cc_3_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc3ca1ca0b2cb01ac2aa1aa0aa0a24a20a2098582b76674174041a3e13263202e22a2189180180180104027001000000 0x1a6c54502c001820000a4493d46c002c6058a368000b64002a6c572268002a6493c26000184854603c54302c001820934024454234933024001840000b5045425093715c93615093435c002b50000a5c93325000295093a46c002c60000b6c93936093826c002a68935264002a6000184800182893202402e46c92c1681b51640c104c0018400b401417015c19145e001c5a001c560324528f634d002b4992f345002b41000a4d92e249000a458e624191b15a9121561b51460cb14590213e8f11328e512e8e11220ce04d0018491cf04500184130c01d0c701592414492c26c3a72600cb16430915431006c9190141b715c9261501b615c92515000f56c0c946c92a36c929360001a6c9282601b515c92315090d06c92635092525092415c90e05c3a72689232641b416c8d106c0b30240018180c401401d140 12 4095 5 31 11 2047 24 16777215
def cc_3_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xd09d00d00d00ca3ca0ba8b81b23b20ae29c99a19818698418408408407676c56066006005845805804e51ba162122009 0x2d6c65446c75a35c95a350001a6c96126096016c95f16095106c95d35c95c25095b150002c6895a46475936c959238001a3464704400183865003400283495746c64f04c001840002b50000a5095546c002c60001b6c002b68655364001b60646044001838954034000b5c000c58002d6c001d68655564001d6095235c002b5095106c00186064503400184094f36c94e238001a3494d13894c134001838650034001b6c588360000a64001a54940024588368001b64000a6c54803c54502c00182045424094814c947140000840944248002a400cc2301e302c00082094135a001b56001b4e939342000a5e001a5a001a56000a52002a4e93c24a946246002a42001a3e58823d0019398e21318e612d9451299431258db12100183d00183500182d000829001825000821000a34585034585250000950000b6c941360000a6c001a68000a64001a6054703c001828940024 12 4095 5 31 11 2047 24 16777215
def cc_3_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf05be03682ed00d805b002f8d5e81bc037802e41dc80b9016e0a590cb0096012c02540bf96309e5418a4094802900481428d0481040a04080800002 0xb50001850001b4497d238000a3400183800283400194c001818002c5e74145a655456002c5297f35a97e356001b4e001b4d000a4d001a49000a45001a41001a3d001a3597c14d97414996e14597b14197a13997913100184d00184900184500184100183900183100092400185097513c00093400181897214427304497725a97625603215e00f15a00e15619115200294e97414a97314600294200193e00093a00093600193200192e00192d97105e00185200184a65804600183e00183200182a0018290d002600182100181d00181a0018190018180d001600181500181100095003225e1a625a0cb256191252002a4e96f24a96e246002a42001a3e000a3a000a36001a3296d15a96c15600192e00192d00182d0018290018250018210018190018119a945f9a745b9a54579a0453001b5f001b5b001b57001b53001b4f001b4b001b47001b4399f25f99d25b99825799325398f24f98c24b98a247987243001a3f001a3b001a37001a3300195f98115e00195d00195700195500195300195200194f00194b00194a00194765714600194300193f00193e00193b00193700193300193200192f00192b00192a0019270cf12600192300185798005600185500184f00284e00184b00184a00184797804600184300184200183f00183e00183b00083a00183700083600183300183200182f97002e00182b00182a00182796b02600182300182200181f00181e00181d002c6c96336875a36464f04c0018406480340018280cd34c000a4c9662401fb04c001840002c5e001c5a001c56002c5295535a95235675a346655345000a4d968249000a4593c24193d23993a2318f614d9671499651458f91418fc1398f213165604d0018497690450018417b903d65203595d34496346c002c606553647b735495403475735c95c35074e35c95b350 15 32767 7 127 11 2047 24 16777215
def cc_3_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81c69c60c60c60c60acdac0ac0ac0ac09e79e09e09c18c88c08c07a97816c66c06c05a95a05a05a052452034f01a000 0x30301c0d713400192899e12497703c96d03400f02c0018281a602400182099c46c99b460001b6c99a36099916c0019600d612400e06c0018680cb06400186097602c96c02499725c99625499524c001a4400192899412491d024002834992348001b4400194899114400284c00184899004400184065d15400192898e12400285c97a05497402c00182898d0240018200018480019580d815498b05c00185896e05400185065c15400192898912400285c97905400282c00182898802400182098535c98425027305c97201c001c5e001c5d66534d986345001a49001a410de14d98314589b05600185598204600184589d04497101e001812001c5e001c5d75935d002b59655355002b51000a5d001a59000a55001a511b415d00f1590cb15502e15189b05e00185d89b04e00184900184200184100183a65b03600182e00182200181a0d5016 12 4095 5 31 11 2047 24 16777215
def cc_3_77 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d032a224c149808e0b1c0228245008a01100a1c0be0b7b02f209e00bc007702ec05d40b50b1f96380c70009891300142428005000a0014000c38003 0x2b5068945c002c509c116c9c01649bf15c0029589be15400295000c234001810002b489bb34400c2480009440b7044002a4c9b92441d223c156024002b5000095c1561489bc358000b549ba25c9b82589b72541532509b61589b51540018289b4024001810000924002b50000a5c001c5400094800195c1d2250000b5c5523509b22589b12549b016c9af1649ae15c9ad1589ac154328150001820001c5f001c5e001c5da4335fa4235ba41357a3d353a3b34f76834da3934b002b49a38347a30345a26343002b41001a5fa2525b001a57a24253001a4f000a4da2324ba1e249001a47000a45a1c24357b241001a3fa1823b001a37a12233a1115fa1015ba0c157a08153a0614f1ce14da0414b9fd1499f91479e41459da1433771419d213f9cc13b9c21379bd1339b312f00192b0019279ab12300185b98105a0018598d40578cb0560018530018518d40478cb0469800457ba03f00183b66603700183300182f00182b00182700182331d01f30d01e00181b0df01700181305f01266515c00195094f0546611540019489a814400285c97f05400284c0018487410440018409a616c00196066014400286c00186865506400186000284c97e0449a4348001b449a32489a22440019489a11449570440de15c00195090b054 15 32767 7 127 11 2047 24 16777215
def cc_3_78 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a10ca184036f2d0d98b21640c09802d347488508a014007c4bc1702e04d0980e51a2340608b103400400000 0x37f1489de1443791489dc14400084837e2589e225431f16c0ce15c9e114c9df1449dd13c0019349db01468a35c9d62389d4034002b48001858002b489d6344002b489d4344002a48002c589d94549d835c002b589d7354002b509d5238001a340018389d3034002924002b500029481d335c6a045c002c509d12589d02549cf15c9ce1589cd1543671501d335c000a5c9ca25016f05c00d3449c8238000a340029340b903400d350002b5016f34417345c9cb4589c94549c7450002b589c63549c51589c41549c304c001840001c54 11 2047 4 15 11 2047 24 16777215
def cc_3_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xf205f6af03780ba0d22e68b34092245122810448204101e0af007023705b80dc06623301980cc06602f103521800420200100002 0xa0325ea002529d124a9c52469b623e9b223200195e19815a02f15600195200294e9ce14a9ff1460029429fe13e00093a0009369ad13200a12e37e12d32102d0e102500f01d0018190e20150018118d00448cf04403746c9fc36c9fb360001a6c9fa2601d414c9e214030f06c0018608cc04431701c002b5c9f425c9f22509e905c06405098504a8d004631601e0640121d335c002a5c9f12509e805c1d235c9f425c002a509e705c9f235c9f1350000a5c9e605c06305098404a8cf04631501e063012000b5c11015c9ec1349eb12c9dc0149e925c9e82509e715c9e615019845d001c5902f455001c519f835e9f735d9f635c002b599c93559f5352002b51002b509f325e000a5d000a5c9b8259000a559f02529ef2519ee2501d415e0ce15d9ed14e9ea1429d013a9c41369b512e9b11229e505e1ae05d1ad05c0018590cb05506205200185198304a8cc04631401e32001d0e00150620129e315c9e01349de12c9dc0143801489e0144 13 8191 6 63 11 2047 24 16777215
def cc_3_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5eb21a66a41a21a209289018e18c18c08637686685a65a05a05a046a4604223e226c2411861610a6081080080004000 0x1b5ea22352a1a34a001b46001a5e000a5a000a56001a52002a4ea1924aa21246002a42001a3e58023d9bc13d0019359b812da20129a1f1259ad12100185a8d205600183d00183500182d00082900182500082131b01e001812000948580358001b54001a6c000a5c545054a1d024000a5c002a34002c58a1b454a1a358000b54002a5ca19258002a54570250a14024000b48001858002b48a14344002948002c58a17454a1625c002a58a15254002a50001828a1302400a45c001c58001c540ce450a031589ed154001848a0704413625c3932508b415431a02c31001c0018108ba46ca0f36ca0e360001a6ca0d26011214c39114030f06c00186031901ca021489ec144a011489eb144a002589ea2540ce15c00195800195400a150a0b14ca0a144a0913c0019340018189db014000b480e346c00a45ca051581d41540c1054a070449e3144a0525c37e2501d115431802c31001c001810392144a02144a0113c000924379014 12 4095 5 31 11 2047 24 16777215
def cc_3_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xd22bacb81ac6aa1a439c49a19a09a09249018c28a14fe4e04644604224204203e23e0383269203108084061041021001 0x2b48a35344002c58a3445465635c001b58001b54002b50a40238001a34a3f138a3e134001838a27034000b4866846c002c5ca3a35877035464f054a3c044a2f344a3a45c002c5076f354002c6c77034ca2e3408d3044000b5c70c35ca36238a35134a2803400182800185806601000d144002c5d001c59002c55001c5177035e65635da3734ea34342000a5da19259000a55a33251a1b239a17231a3215d9ce1599c9155a311519d913d9c613574505d00185965505500185198604a8d30467bd03d66703531c01e065012a2f35ca2d238a2a134a28034002b48a2d344002b48a2a344002b48a28344000a48002c58a2e4547bc36c65635ca2c238001a34a2b138a29134a27034000b5c582350001a54a22358000b54000a5c001a58000a54001a50001828a1d024001b5c580350000a548d2054000a3400084000c13c000820 12 4095 5 31 11 2047 24 16777215
def cc_3_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xca039207102e181c1058006fc0de03bb037602ec05c82b9016c0ed40d0159b0b24263c1c7808e031c0238044068800ca8c42a84080506040c0010000 0xa55134a54044a5e344000a44a53154000944a5d044030134002a40002934000a4ca52154002b50000a5c001850192134a55234a54034000a5ca5324ca52148000a3ca5c35ea5b352a5a34aa59346a5825aa57256002a4e002a42000a36000a35a5615aa5115600093600093500093400092e00092d0e603da5003500182900182133314c00193c00192c0018283230240e624c000a44001a38000a3000192c54a04c00183032301c00181000294000092000184800195000294ca4814414513c000934001924144014a4c34a001b46a4b25aa4a2569ae15ea4915a8dd156a4715200294ea4614a67214600294200193e00093a00093600193200092e00192a00192900192600092200192100092000185a8d605600184a66b04600183e00183233102e00182900182200182132301e00181db7d45f002c5bb76457002c53000b5fb6f35eb6c35b000b57b6a353b5e352000b4f002b4bb5934a000b47b53346002b43b5125fb5025bb4025ab3c257b1f256b1b253002a4f002a4eb1924bb18247002a43002a42a6b23fa4f23d000a3b000a3a000a37000a36b12235b0f15fb0015eafb15bae615aae1157abe156ab3153a8d15200294f00294ea8b14ba8014aa7e147a6c146002943002942a6b13fa5f13ea4f13d00092f00092e00092d9ab05f00185b8d505700185300284f00184b66a04700184300183f54903d00083b0008374950350018333b702f00182b0018290e5027001823001821a4e01f32201d00181b001819a4d017a45015001813001811002c5c001c58001c54656450002b58a37354001848a3c04471b45c002c508c53548c746c70e34c002b40002b48a36344 15 32767 7 127 11 2047 24 16777215
def cc_3_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xce4e607301980cc06213101880b835c02e01682b015802b835c0aa15501946b845a0ad0130e980422a1010808404201d10e0201c 0xa5a358000b54a7f348002a5c000a50002a4000295ca72148002940000948a7b250000950a7a05c001850a75344a78238000a34002934001838a77034a75350a7425000094ca6f13c002b5000094ca6f13ca7d45ea7c45aa79456a76452002b5aa73356a7234e002b4d000a4d002a49000a45002a41002a39002a31a7115aa7015600294e00294d00094900294500294200094100094000293ea6e139002932002931a6d04d00184967204500184100283d66d03554b02d002825000a48000a44000a3400092c192234002b48a69344192248a621540009440018480b7044002a4ca6724403023c001828156024002b5000095ca6214c001850000934a6a35a000b56a6825ea6625aa65256a64252002a4e002a4a002a46002a42000a3ea6023da6315aa6115600294e00294200093a000939000936a6013100092600092500182d001829001825001821001819001811 13 8191 6 63 11 2047 24 16777215
def cc_3_84 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09c09449409409408c48c08c08c08c08c08068008008007c24b94623c53a13813613603603603602e42a22a0034001 0x2a78a254e93c000a49526052a6ca654d144a99278288052a5c2e54b04ca950895280f2a4c16000c1ca9029551e51aac92d558256aaf2bd55c57400aa755694d002a9950652aab0a3555145aa728800550aa989f55193daa027953e4baa709699401da980340030640060c549016a9102b51c05000608d37944000a680059729c92a54614c002a780054b000a92001750002a914ea512a149e000c18a840294de5100029a54525aa894ac00593800b2154415ea872b550c55aa0ca9001546a7228a0054faa089e80152e002a5aa980f400a1a99381d00183350205400608800640 12 4095 5 31 10 1023 23 8388607
def cc_3_85 : Nat → List (Nat × Nat) := unpackCursorV4 0xd25d00c04c00b82b80b02ac1ac0ac0a428097047006045c1503404400400286280280202200200200086080080002000 0xae045eab645dadf35d002b59a79355002b51ade34dadc345ad525e000a5da66259000a55adb252ada251ad9250ad524ead3249ad1242ad0241acd23aac923603215d00095902f155000951ac8149ac5141a5112dac0125abf05d0018598dd0550018519af04d8d804554d02d497025abd15cabb144ab913cab5014aab15cabb154ab9154000934000924a9715cab5154aae26cabc26400295caba154ab814cab713cab612c001818ab4014aa9144aa213c000924a90014ab115caa8134aa112ca8f014000948000954aab144a97014a75144aa513ca9b018a96014aab15c00294caa413ca9e12ca9a018a95014aa914aaa8146aa514caa4144000934a9d12ca99018a94014aa214aaa1146 12 4095 6 63 11 2047 24 16777215
def cc_3_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0c9b3b0b0b0b0b0b09490828079787871696868684c3a383823202020200400 0xacf238002c50ace238add15003035cad8234ad7134ad6034000a5cad4128ad225cacf140ace344acc350002a50acb13caca03ca5223c00095cac7144ab913cac6014ac4250ac3240ac2238ac102c 8 255 3 7 11 2047 24 16777215
def cc_3_87 : Nat → List (Nat × Nat) := unpackCursorV4 0x8618227856c66c06c06c06446216016006005c25c05c05c05635415405405215014c24c02162002001a318104a002000 0xa695a85500029200154ca752883244f00060c0a2014aff4d95c09929592657f14cafd2795f84b2be9a257ca44ad22895f01100c09a001534af44995e6132bc5a457813caef0780609400029a0c913cad42a8001492bddaf57b352af56955e4d1a9591ed77235aed2ad5c055400aa754394aaec28c00550abac9f57513dae925d5d04b55381ea4d83532b03a003066b9c0a800c11002ea00019700062852913c000ed95cad82b91a8000668ae34c95c4962abcb6570158abc2a14a24f0002ae56a12c 12 4095 5 31 10 1023 23 8388607
def cc_3_88 : Nat → List (Nat × Nat) := unpackCursorV4 0xe22e01dc2c2dbc3a8a9e59a29249209208a46156006004e94c14c04c04c04a14a048148048048042342040140003f001 0xb0615cac7154000924b0505cac6054002a5cb1e254ab824c000a44b1d23cb0416cac516400092cab6128000924afc120001828b1c024000a44002a3c002944b1a458a8c24c000a44002a3c00295ca6e15400092c002928000924002920a5a358000b54002a5c002a4000295cac3154ac4134af114aac214600092e00092daef04aac104600081e00081d000b5eb17352002b4a000b49b16348000b46000b41000a3ea6023daee15aac015600093eb1513db1413c00092e00092d00083e00183db1303c000835000832b11360000b5ca5b350b10268000a58ae3254aff168aae160aed154002c54000a54ab1144000954b06144b05014000b5cafc45eaae45db0e35db0d355a7d34d002b49b0c345002b41b0b259b0a251000a4db09249000a45a64241b0815ab07159b02156b0415103214db0314a000949000948b0214602f1450009419b005d8da0559ae04d001849b01045001841abd154 12 4095 5 31 11 2047 24 16777215
def cc_3_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40da028934409c1ca125011848c042121010027c13c09b0cd80661b00d800b825422a01482a0150028012869404a02501088021 0xa5cb3f46c002c60000b6cae5360b3b258a5723cb3e16cb3d06c001860002b5cb3825cb23050002a5cb36250b2605cb22050b3825c002a50b2505c001850b36350000a5cb2915cb21050002b40001830002940001840001a40002940b3435c002a50b33234b32134001850b31034002b50b2f25c001850002b50002a5c001850001a4c002940b2c350002a50001850b2b03cb29150000a5c001c5cb26250b2515cb2335cb22350001a5cb21250b3b45eb1d45db3a35e002b59b39352002b51002b50b3725e000a5d000a5c000a55b35252b3024eb2e242b2d23ab2a236b2815eb2715db0214eab0142a8913aa70136a6112ea5712db2405e001859b2005200185100185054f02d4a002532d01da4a015 13 8191 6 63 11 2047 24 16777215
def cc_3_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x986e5c193124c09109ae66a05a4165119015a28ea03904d442b28ac02b00ac0271098124089002400882220088022008801f0c7c0007c000 0xb5e000b5db5a34ab68346b4b25ab2e256002a4e002a42a5b23db6723ab66236b62235b1115daf615aad1156ae4155a5b13daf613ab61136ae5135ad913400092e00092d55203db5f035001829001821acf144000b5cb5d250ace144002934002a40b5b134002c5ab5c456002b5eb5a352000b46000b45b4a25ab2d256002a4eb1a249002a42002a41002a40a5a23d002a3a002a36002a35af515aacd15600294e00294da7f145002942a5a13d00293a00293600293500293400092e00092d00184900184155103d00283500182900182132f01da4c015acc134000944af414aacb146000936000935000a4cb4814ab2b14600193a00193600292e002922af304aaca04600081e00081d000c5eb58452000b4e002b4db4725ab2a256000a4eb5724db5624c000a45000a42002a3e002a32af215aac915600094eb5514d00293e00293200092e00092d00084e00184db5404c00084500084200183d00183500182900182100181d001815030240000b5ca5b350ae3254b52154b3b364a5834cafe24c000a44b0716cac816400092cafc128000924ab6120b4f344b2f244b4e144b4d044b34234002a40002a34b4924cb4804cb45348b4413cb4303cb4c35eb4b352b4a34ab47346ae3256b3b255002a4e002a42b4623d000a3a000a36b42235b0815eb1015dae2155ab2152a8a14aa71146a6313ea5813d00092dab212ab4112600092500092455003d4a303500182900182132e01da4b015 14 16383 6 63 11 2047 24 16777215
def cc_3_91 : Nat → List (Nat × Nat) := unpackCursorV4 0x820bbadd44ea0721b901c80dc46072b29504a044e12320f143de1d08e804d422207503801820c004102001000800118080040001 0xb5b240000b5cb5a350b81258b80254002a40b0e16cade164a7d15cb7f158b7e154a83150a74144a7b134b5d348add154000924002954a75144001818b78014000b6cb7c360b5c348b7b26cb7a260002a4cb7916ca87168a79164b77160b0d15cadc15400294ca73144002a4e002a42b4f23ab33236afa13aad813600092e00092d00182900182100094c00092caf914aad714600093e00093d000a4400092cb4e14ab3214600093a00093600292e002922001819001811b4d14ab3114600193e00193200292e002922af804aad604600081e00081db6e45e000c5d000b4d000b4a000b46002b45b75344b4c25ab30256000a4d000a4a000a46b74245b73244002a3e002a32af715aad5156000946b72145b7114400092e00092d00084d00084a000846001845b70044001829001821030134b6e34cafd238b6d234b0b16cad3164a6a14ca6613cafc138b09134ab6130002a40001820000c6c000a48ab7238b6b234b0a16cad0164a6413cab6138ada134afc130b6924c002b40001830b65348b6413cb6303cb6023c 13 8191 5 31 11 2047 24 16777215
def cc_3_92 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd09ba037406c84cd199a032426480c7058a0b1406280bf0d7e02fc05f80b90d1ab234046808d011a02340438687010e020432baa04a606040410001 0xba0348b9f340b8f03cb85030b9d348b9c340b9003c406030ba8458ba7450ba626400295cba4154ba114cb9e13c000934b8e04cb84040001818b9b014000946000945b99019aef011b97148000944000828aef020b9435c002b50001a5c1e325000095cb9315000284cb91044b9003c001834b8f02c000824002b4f002b4b002b47002b43001a4f001a4b001a47001a43001a3f001a3b001a37001a3300094f00094bb9814a00094700094600094300093f00093b00093700093300092f00092b000927000923b9604fb9504bb92047b8e04300283f00283b00283700283300182f00182b00182700182300081f00081b000819000817000813b13011b8a35c002b50000a5cb89250b8805c00185000294cb86144b8513c000934001818406014002b4f002b4b002b47002b43000a4f000a4b000a47000a43000a3f000a3b000a37000a33b8c14fb8b14bb87147b8414300293f00293b00293700293300092f00092e00092b00092700092300092200184f00184b00184700184300183f00183b00183700183300082f00082b00082700082300181f00181b001817001813002c5f002c5b002c57002c53000b5f000b5e000b5bbd035a000b57000b56000b53bcf352000b4f000b4e000b4b002b4a000b49bce348000b47000b46000b43002b42000b41bcd340000a5f000a5bbc625a000a57000a56000a53000a4f000a4b000a47000a43000a3f000a3e000a3dbbe15fbba15bba9157b9a15300294f00294b00294700294300093f00093ea5f13d00092f00092e00092b000929000923000922b1212100185f00185b00185700185300184f00184b00184700184300083f00083e00183db8d03c00083b000839000837000835000833000832001831b8303000082f00082b00082700082300181f00181b001817001813000924000a4c00184000295c 15 32767 7 127 11 2047 24 16777215
def cc_3_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6ca22a20a019089008847e57c17a17a06e66e06266206205a45a05a05a05242f22261661411400c40c00c0006000000 0xbc5368bc4360000b5cbc3358000b54a64350bc2348bc1340bbf258000a54b9603cb8c030000948af1140000a34bbd458bbc450a6324cbbb14c000938aee130b9504cb8b040bb9348bb4340b9403cb8a030bb4248002a400302301e302c001820000a5c000b5c000b5cbb0350002a5cbb4250bac05c001850000b5cbaf350bb225c002a50bab05c001850bb0348baf340b9303cb89030bad2581e3250bac238bab230bb846c002c60000b6ca66368000b64bb7360bb6358bb5350bb3348bb1340000a6cbae260ba6150a6113cbaa06c001860b9203cb87030ba014c000944ba313c002934001818b9d014b9f14c00094400293cba5134001818b9c014ba213cba3348ba5340b9103cb86030ba3348002b40192230ba2154b9003c001830 12 4095 5 31 11 2047 24 16777215
def cc_3_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf11af00ae81a396a301a202a181a180a180a180a0038ea37ea0574f4b183c9d26ac11aa11010f040f000f000f000d8303150300028102800182018001800003 0xbe435ebe3352002b4a002b46be225abe0256000a36000a3500095abd4156bdf136000935b14134a6012e00092d00183d001835000954000c5e000c5d002b4d002b49002b45002b41000a5d000a55000a4d000a49000a45000a41bdd159bdc15103214da9f14902f145afc14100184d001849001845001841000a5cbd523c00095c000934bd725cbd624cbd5148000c5e000c5d002b5d002b59002b55002b51000a5e000a5d000a5c000a59000a55bda252000a51000a4e000a4d000a45bda242002a3a000a3603215dab615902f155ae9151bd9149bd814100092ebd412d00092500092200185d00185900185500185100182d000825000b5eb6e352002b4a000b46b1d25aae3256002a4e002a42a6023d000a3a000a36000a35aaf15eab615aaed156afc15200294e00294a00294600294200093ea6013d00092e00092d00183d00083500182900182100181d001819001815001811002c5f002c5b002c57002c53000b5f000b5e000b5b000b57000b53bf3352000b4f000b4b002b4a000b47000b46000b43bf225fbf025bbec257be7253002a4f002a4b002a47002a43000a3f000a3ebde23d000a37000a35000a33000a3200095fbdb15e00095b00095a000957bd315600095300095200094f00294e00094b00094a00094700294600094300094200093700093600093500092fbd212e00092d00185f00185b00185700185300184f00184b00184700184300083f00183d00083b00083700083500083300182f00182b00182700182300081f00081d00081b001819000817001815000813000811000b5d000b55000a56000a55002a4e002a4a002a46002a42000a3e000a3a000a36000a32bc515dbb615500093e000932a6612d191129bc312519812100182d001829001825001821000b5dbcc35a000b56000b55000a5e000a5d002a4e002a4a002a46002a42000a3ebcc23d000a3a000a36000a35000a34000a32bc415dbb5155000939b17131a6412d198129bb712519112100182d001829001825001821000b4f000b4bbcb34a000b47000b46000b43002a4f002a4b002a47002a43000a3f000a3b000a37000a33bc214fbbd14bbb3147ba814300093f00093b000939000937000933b1613100292f00292b00292700292300184f00184b00184700184300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813000b4f000b4b000b47000b43002a4f002a4b002a47002a43000a3f000a3b000a37000a33bc114fbbc14bbb1147ba714300093f00093e00093b00093700093300093200292f00292b00292700292300184f00184b00184700184300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813000a34000a46000a45bc8129af1121bc834819213cb9903c000b5ebcc352002b4a000b49bcb348000b46000b41000a56000a55000a3ebca23dbc923c00093ea6a13dbc7129aee12100083e00183db9803c000835000832000a54bc0348000b44bc0348b6423cb9703c 16 65535 7 127 11 2047 24 16777215
def cc_3_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb03720ae405c01b7032495068a08041007c0cf80178f2c0656048451080210042005c50b8017002e005c0050d0a0014001030181020204000010000 0x156024000a3400192800192c001850bff35a001b569ba25ebfe25a8e7256bfd252002a4ebfc24a67c246002a42001a3e000a3a000a36001a32bfb15abfa156001939a5013100192e00092d00092c0019290009250019220019219b405e00185200184a67704600183e00183214e02e00182d00181a0018190e8016001811cd045f002c5bccb457002c53000b5fcc935bcc435a000b57cc1356cbf353000b4f002b4b000b47002b43cbb25fc9d25ec9825bc8525ac83257c7d256c79253c6f252002a4f002a4ec6e24bc6324ac62247c58246002a43002a42a6b23fbd223ea4f23dc5415fc5315bc4415ac3d157c0b156c0715300294f00294ec0514bc0214700294300294200093b00093abde139000937000936a6b133a4f1310009270009260009259b305f00185b8e305700185300284f00184b67604700184300183f00083b000837001833c0102f14d02d00182b001829c00027bf90250018230018213b801f00181b0018190e7017001813001811bf734803013cbf603c000b5e000b5d002b4a002b46be323dbf523500095abda156bf4136000935bc9134b6e12e00092d00183d001835000b5cbe3350b3e154af0134be234cbdd26cbd9264b1d23cbf114c00094400092cab6128a9f124000920bef46c002c60000b6cbee360beb250be023cb5216cae312cbed06c001860beb364bdc26cbd826400295cbea154be914c00094400092cafc128ae9124000920001818be8014be6344be1254000a44bd6154bd7144be5044b64134bd5254000a5cbe124c 15 32767 7 127 11 2047 24 16777215
def cc_3_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc06c0af1d741b615b02c85601b005802c01504a805306903480a40500a58aa6252029014808484009c10d046411e5081c08e001 0xc1f124c1e024c2c34ec2b34dc2a24ec29242c2823ac27236c2614ec24142c2313ac21136c1404ec0d042c2003ac1d036a6215c00095ca6214c00295cc1914c002a50001c5cc16250c1505cc1403cc0f14cc0e24cc0f240c0e140c1235cc11350c1025000195cc0d14cc3c45ea6345dc3b35e002b59c3a352002b51002b50c3925e000a5d000a55c37252c3624ac35246c3215e00095d00095c000955c1a152c2e14ec2d14dc1c14cc1b145c1a142c1813ac17136ae312ea5712dc1305e001859c0c05200185100185010701dbfa01500295cc0a154c0914c000944bbb134a6312c001818c08014000934c06358002b5000293400292c000a34002940000b40000b5cc04350000a5c002a58000a54002a50002a4cc0324400295c0029400e634c0e924c001a3c00192400183814e034001810a5024c001a3c00093c00193014e02c00182000181800093c 13 8191 6 63 11 2047 24 16777215
def cc_3_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc30fbc6b4996428c5f46d165581603dcf0384d12148020080200621804210040088200800200000 0xc4346c002c60000b6cc42360000a6ca66268000a64a64260c4025cc3f254c3c158be0138a57130c3e06c001860ba2124002b5cc3415cc2a14cc12050c3825000295cc2914cc1605cc1105000095cc2614cc2524cc38350c3325cc2424cc10050002b50000a5caa1124001850002a40b3215c00094cc2113c001840a62340c3425c002a5000095cc33150c1505c001850c22124c1e034c3135cc30234c21144aa1138c2f034c25140c0f040c22124c1f024c25240c0e040c22124c1e024 10 1023 4 15 11 2047 24 16777215
def cc_3_98 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40e80b383981ca0e50204afc17a13d01a12b865a0ac05600b004e2a6053009414612108f847c03e01b102ac1400610300084001 0x95c000a34002938a67348000a4c00094cc6045ec5f45ac5e456c5d452c5c35e002b52c5b34e002b4dc5a25a002a56000a4d002a49000a45002a41002a39002a31c4b15ac1715600294e00094d00094c00294900094500294200294100293e00293dc03135002932002929a59121c5904d00184967c04500184100283d67a035000a34000c54a62154c57358000b54c5626cc55264000a5ca66258000a54a64250a61154c3c264be2248a58240000948a56140ba1134aa2234b4e25cc50344aa2248a62154000944c4f044c3112400294cbd5154b44134a52154aa2134002b40001830c47348aa2230ba2154c4603cc5235ac51356c4e25ec4d252c4c24ac4b246b1d23ea5823da61156c3c15500294e00294200093ac4a139000936c49131c48126c4512512f02dbfb025001819001811c4135c000a34c41250be1128000c50 13 8191 6 63 11 2047 24 16777215
def cc_3_99 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0c36c20c01b84ac6aa1aa0a81a42a40a21a209e29e07746876616416405865805045005004e14e01ba0c70c0025001 0xc8245ea6645dc8135d002b59c5e355002b51000a5dab6259000a55aeb251c80249c7f24100095d198159000955191151c5514dc3f145c7e05d0018598e7055001851c7c25cc7225c002940000928001810c7536cc7b364a5b34cc5724ca6623cc7a124192234c7725c000a54c72124000a34c7215c00092cc7835ac76356a6825ec7525d002a4ec6624ac74246002a42b0923ec7323dc4d15ac1a156be3139a5b131c71126bb712515302d001829c70025001821002b5cc5b354a5a34cc0424c002a3c002950002924a6925ca78234a69344a78248c19154002944001848c6b044a67244a7b23c001828c69024000a34002c5ac6d456c6c35a002b56c6a25ec6825ac67256c66252002a46c5b245002a3ec6523dc4c15ac1815600294ec06149002942002941002939a5a13100292600292515002d001829c64025001821002a5cc5b248002a40a5923c00095c00295000294ca69344a85248000944001848c61044a67344 12 4095 5 31 11 2047 24 16777215
def cc_3_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xde344ae105080820c101c12d046803011800c006002b15502a805402a013089804c026011088804400b5c5800890208100002000 0xca014ac9f146c4f04ac2f046be5019a5d011a6445ec7545dc6034dcba34a002b49002b48cb9346cb8345cb7344002b41cb525acb4259cae256cb3251000a4dcb024aaa6249aa0248cae246000a45afc241c5615dc4e15ac2e156c40155c1c15400094dc4e14a198149cab146000945000944191141be4129a5c1219ba04dca704a001849001848ca2046ca1045c9e044001841c7c254c4123c000928c9c36cc82364002a5cc9b254c4224ca6423cc9a124001828c99024a67244c9323cc8f028c8b024002a4cc9223cc8e028c8a024c9334cc92344000a34c8d038c8903400092cc8f24cc8e244c8d23c156024c8b14cc8a144c8913c00192ca65256c82255002a4ec9724d002a4cc6824ac96246c95245c94244002a42ada23ec9123dad923cc90126bc312515502dc8c02a001829001828c88026c87025c86024001821a56368000b64c84358a6826cc82258c7b250a63168000964c1b154000a5c000a5c 13 8191 6 63 11 2047 24 16777215
def cc_3_101 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a334260bee70cc21802a654099130242480900eb9c12ea5c0b8107200400800a61402444809003004008001 0xa5e23ca5d12c002c58cbe454cbd368c09358000b54c9c268c75260a65254a5c23cc2d164a63158000954001858cbc054a69344cb2248c28154002944caa048ca6044002b5ccb1238caf234c27144c50138cad134ca9038ca5034cb623acaf236c5013ac30136be6129a5e121cb6344c77244000944ca0044000a54c72124cb2348cb1344c23154aa2148cac144ca8048ca4044c2212419235ccaf234c21144000934c9f034a62454002a38cad234cac138000934001838ca3034caa348ca9344ca8248c201540019440b7044c1f034001b4cca6238ca5234ca4138c9f134c1d054c4f038ca3034c1e034 11 2047 4 15 11 2047 24 16777215
def cc_3_102 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60bea0764e6c80d901a41ee0d33d16504ca0184230806100be09505a9815300a405480248949007c2cf801f003d027a0088d91002102145c280000a 0x193144a8513c00093400181817801400094cce445e002c52002b49002b41ce325ace2256002a4e002a4dcdd245002a42ce115ece015acdf156cde152002946cdd14500293e00093a00093600293200292e00292d00284d68004500801d0018190ab01500181100294c001944cda13c00093401a12c0019240028149bf15ecdb15a8ed156cd915200294e00194a00194600294200293e00093a00093600293200812e00192a00192601612298905a8ea05600284e00284200283a00283634502e06802200281e00281d002c5fd1445e002c5b002c57002c53002c52002b5f002b5b002b57002b53002b4f002b4b002b49002b47002b43002b41d1225fd0f25bd09257d04253002a4f002a4d002a4b002a4a002a47002a46cf7245002a3f002a3e002a3b002a37002a33002a3200295fcf115e00295b00295a002957ce515600295300295200294f00294e00294d00293f00293e00293b00093a00293700093600293300293200292fcdc12e00292d9bd05f98705b8e90578a005300284f00284d00284b00284767f04500284300283f00283b0028370028333b902f28002b0ea02706702300281f00281d00281b001819002817cd8015002813001811a85234002940a67244b5b23c001828cd502400094c001840cd6358000b54c6025ccd4258cd3254c66250002a4cc5c244cd2158cd1154002940a69354000954ccf26cc68268c5e264cce260c6d248002a40ccd16cccc16000294c000c64cb436cc80364a6423cab6238aa6234a66230000948000944cca128c9a124af0134cb535ecbd35dc84355c78352c6c34ac5a346000a56000a55c7823da5623ac09236cc8235aa0234c5215ac3615600294e002942000936000935cc712acc6129cc5126a5612115a03dbff035001819001811000934000c5ea6a45d000a5ecc325db7125ccae24ec76242002a3a002a3600095a000959000956cc2151c5114ac3514600293e00293200092600092500182d001825001819001811cb336cc7f364b6e34ca6a24ca6623cafc238aeb234a64230cc0128c7a124 15 32767 7 127 11 2047 24 16777215
def cc_3_103 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0ef03781b03d806c03583595ac056029874c0a603969c02dc16a13501906c806403105880b835c005a42020c10408104080001 0xce8154002b50cfd250cfc050002a44d0245ecff452002b49002b41cfe25acfb256002a4e002a4d002a3e002a3200295ace7156cfa14e00294dcf914ccdd12e00292dcf804d0ec045281029069021000954002934cf5014002c5e002c5d002b59002b51002b4d002b49002b45002b41002a5d002a55000a4d002a49000a45002a41cf6159cf415103214dcf314902f145cde1419c105d8ec0559bf04d001849cf2045001841002b5c193144ce824400095c00294c002934ced014cea034ceb350ce9340ce8148002c5e002c5dcf035e002b5d002b59002b55002b52002b51002b50cf034e002b49002b42002b41000a5d002a59000a55002a51002a4d002a45002a39002a3103215dce015902f155cef151cee149cec14100293d00293a002936ce713500292e002922ce605d0018598ed0550018519c004d8eb04500283d682035031144002924002b5000294803135c 13 8191 6 63 11 2047 24 16777215
def cc_3_104 : Nat → List (Nat × Nat) := unpackCursorV4 0x9703280d1e6a3804700880d100210242008204c0897812c065800ac0908a210040047c08f801e022a245400a80150026081c6038006020c001408005 0xd1f04c001958d1e15416105ce0145fdfa45edf745bdf445adf0457dd8456dd1453dba452db435f002b5bdab35ada5357d98356002b53d3b34fd2f34ecdc34d002a5fd9525b002a57d8e253002a4f000a4dd8d24bc63249002a47000a45d8c243d83241002a3f002a3b002a37002a33d7f15fd7b15bd6915ad5f157d43156d3c15300294f00294e00294d00293f00293ed3b13bd2f139002933002932cf7131c0212f00292b002927b181239c205f98a05b8f30578a2053d2e04fd2504dd2104b001849d20047160045d1d04300184100283f79e03b68b03700283355302f00282b0028274750233ba01f28201b0ee01706a013d1b34003114cd1a04c00292e002922d1624c002c5e002c5d002b49002b41d0224dd19245002a3e002a3200295acf0156d18146002945d17144ce412e00292d68904dd15045002b40d0245c002c50d13154d1114ccfe354002a5cd10254cf616ccee164ce313cce012c002928cf3124002920cfd24403135ccfc244d0e46c002c60002b6cd0d360cfb244d0c16cce212cd0b06cd0a060cf505cced054002a5cd08254d0724c002a44cf416ccec164cde12c002928cef124002920d06028d05024d03144cea044d01348002a44ce9154ceb144d00044 15 32767 7 127 11 2047 24 16777215
def cc_3_105 : Nat → List (Nat × Nat) := unpackCursorV4 0xc606302d915c4ac0d602b01445a2050067833819c04e02586e916c23409982cc06603205900c8064012807863c01a1061c00c000 0xd4215c00294cd41144d4013c002934d3f12cd3e018d3d014002a5c002a4c002a4000292c031144d39348002a44d32154002944d38044d31254002b5019314c002b50d32340d31148d3a45ed37452c06349d36341d3525ad34256002a4e002a4dd3315ad3015600294e00294d00094c00292e00292dd2604d0f3045001c5cd2635cd24058162054001b4800194816f05c001a4cd2d45e8f545ad2c4569c7452d2b35ad2a35600834d001b49007345001b41000a4dd29249000a45555241d2815ad2715600294d001949002945001941d26139cf81319c305e8a40521620460a704579f03a68c03655402e47702228301a0ef016d1f044236034d2302cd2304c001840d2415c0019500a7054254044d2203c002834777024001c5c0f035c0f334c68e15c16204cd1e040 13 8191 6 63 11 2047 24 16777215
def cc_3_106 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc189b00e00c0180300584b01602b0d03a0130a604828c318230403801001f0be07c0f81c183b00200000000 0xd5535c002b5000295cd4d150d4905cd47050002b5cd5a25cd50234d59128d58024d55250002b50d4c150d46050002b50d5223cd50250002a40002a50d4d350d4c250d45050d49250d47350d46250d45150d5e45ed3f45dd5c35e002b59d5d352002b51002b50d5c34ed5b349d57342d56341d5425e002a59d53252002a51d5124ad4f246d3423ece223dd4e15ed4b152c18139d4a131d4805ed44052d2703d109035002b40 11 2047 5 31 11 2047 24 16777215
def cc_3_107 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08257667417407406c46c06a16816806616606606606036005c25c05823523402a52812612602222012001e100f 0x193344d7e248000a44001848d7d044d5e264d35248cfe240d7c15cd33148002940d5a144d6d344d79238002934d78034d7634cd6d350002b50d6d344d70248d6f044d31154d6d14cce8154d6b14cd7a45ed77452d7535ad74356d3534ece334dc4c249d73241d72156d5e155d7114ed6e14d00293ed6c139002932d6a131d2804d13004503135c000a5ca7b25016f05c001850000b5cd6445cd64350000b48cfd130cfc130d6846c002c68d67464002c60d66458d65450d6336c002b60002a6cd62260d5e158d34138cfb130d6106cd60060 12 4095 5 31 11 2047 24 16777215
def cc_3_108 : Nat → List (Nat × Nat) := unpackCursorV4 0xee07313981cc0e607206daf681b40541aa01500a024f067813818853d1dc0ae006e0b509a80d016802f156842e21600a04482009 0xda035cd9f238002934d9e034d1114c002c5e002c5dda235ed33359da4352d41351da3350da234eda1349d9d342d9c341c6d239d8b231d9b15ed33159d9a152d99151d7414ad4f14600293e00293dd2a03d168035a78238c6c358000b54d9725cc68258d96254d88250bb434ca7b240d9304c001840a75340002940000b5cd8a350d9425cc66258d92254d85250002a4cd91244d90128d8f124c0645c002b5cc65350000a54c0324400295c002924d3645cc65358002b54000a5c00295ca7b234000b48000948a7b250a75244a7823c002924001828d86024000a40000920002c5ad8b456002b5ed8a352002b4a002b46d8925ed8825ad87256d85252000a4e002a4a002a46000a42002a3ec6523dd7315ad4a15600294ed36149002942002941c0413d00293500292d00092900292500092155603d00283555502d001829d84025001821000b54000b50d82468d81460d6845c002c58d67454002c50002b58d80354d72154 13 8191 6 63 11 2047 24 16777215
def cc_3_109 : Nat → List (Nat × Nat) := unpackCursorV4 0xe206a1f5019067553a01c82e407203805714b415a02d01488a0150024111824132000f047803811c0032c1800420008000000000 0xdb124cdc1244001a3cdc0128dbf124d78028dbe024db134ad9e346d7804ad58046d38039d00031db845ddb045ad9d456da8455d6835edd035d002b4edb034dcde34adaa346dcf345da3344002b42000a3ddcd23adcc239dcb238dc9236000a35000a34d85231d8115dd7715ad57156d65155d37149cff14100293dd7713a198139dc61360029350029341911319c703ddc203a001839001838dbd036dbc035dbb034001831000b54000b40db9468db8460d6845cdb7458d67454cde450daf354ce434cdb6158db5154da0344193344db2238002934db1034193350d7614ad5214600293a00293600294cdb345edb0452daf356002b55dae34e002b4ddad34c002a49002a41d7515ad5115600294e00294d00293edac139002932002931d2b04d16a045000b5c000b58d6846cce0468d67464daa460da9458da8450002b58da716cda616000293c002930d6d14ad5014619335c 13 8191 6 63 11 2047 24 16777215
def cc_3_110 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40a40a40a40a409a56d76c068268066166064148e4613a63a02c72c02062001651601600a60a00a00a0005000000000 0xddc35c001a5cddb250dda15c16f05cdef45edd545ddee35eded35ddec35cdea25e000a5d000a5cc68259000a55de8252de7251de6250de415ede315dddf05edde05dddd05c00185916e055dd9052001851001850d6445cdd735cd3934cd3834cdd056cdd6564d9c464d3745cdd535c002b4cd41344dd4238002a34d56164d3f138002934dd3038dd2034000b54dce238dca234d6d138dc8134dc5038dc1034db234cdce344000a34d79138dc7134dc4038dc0034db234ad9f346d7914ad59146d39139d01131dca244a7823c002924001828dbf024002a4cdc8244dc7128002924dc3028dbe024dc5344dc4238001a34dc31340b9034 12 4095 5 31 11 2047 24 16777215
def cc_3_111 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0bc1b25b208b48817c66a96a06a03f63e03e03e02c92a12052002002001841800e50e00e00e0083080080080080004 0xb4c03134c000a4cb5b2401fb04c001840df845edd045ddb335ada2356e00346dff345000a4ddfe249000a45c66241d7a15ad5c156dfd146dfc145d3a139d0213117304d001849dfb045001841dd7354193344a78238000a340029340018380b9034df956cdef564da1464df835cd33348002b40d5b16400293cd3f130db945dda9455d67356def355002b4ece034adb7346002b42000a3ddf6239000a35d88231d8215dd6615500293d1911390029351981318f503d001839df5035001831d6846cdef458dd6450d6336c002a6cdf3260da716cdf206cdf1060000b5c000b5cdeb25cde9250de205cddc050a7b45cdeb25cde105c001850de935c000a5cde515cde005cddb050000c5cde5150dda050001c5cde225cde115cde0150 12 4095 5 31 11 2047 24 16777215
def cc_3_112 : Nat → List (Nat × Nat) := unpackCursorV4 0xc70f8e03101e200c30386030c06082be07407a6834c02910f22023c147808711021a040408081010201ec33d015e38bc01740ac0507a202180008000 0xb48a69344a85248e18154000944001848e1f044a67244001828e1d024002928002b50e1814c000a4000923000092ce2035a002b56002b4a002b46e1e25ee1c25ae1b256e1a252000a4e002a4a002a46000a42002a3ea8223de1915ae1715600294e002942002939a8c13100092d00292900092500292100283947b03155902d001829e16025001821a8224c002a44002a3ca6e15400293c00092ce1101835e01434a154e1314c0029446a313c00192ce1002835c024e1113ce05014691154e1012c00192000285c237054e0f04c0028440ab024002a5c0f325400192c69005435c01ce0401000194c169144e0913c00093400192417801400194ce0c25ae0b2569cf15ee0a15a8fa156e0815200194e15d14a0a714600194255913e00093a000936e0713200292e00192a00192600292298e05a8f80567a104a6a204655803e47a03237102e06d02235c01e00801de0501c001928e0412401505478903c00802cee845fedf45e002c5bedd457002c53ed6452002b5fed135b002b57ecc353002b4f002b4bec9349002b47002b43ec1341ec025febf25beb225aeae257e92256e8e253002a4f002a4ee8824dd3b247d2f245002a43002a42c0523f002a3b002a37b19233e8515fe7b15ee7715be6715ae63157e4b156e42153e25152d3b147e24146d2f145e2213fe1513e00293b00093a002937000936e14133a8013200292f00292e00292d9cc05f98c05b8f70578a505300284f7d504d7a004b6a104768f04500284355703f00283b0028374780333bb02f28402b0f102706c023e1201f35b01de0e01b001819e0d017e06015e03013001811df9468dd0460d67454d80354d3a34cdb5154000b5c 15 32767 7 127 11 2047 24 16777215
def cc_3_113 : Nat → List (Nat × Nat) := unpackCursorV4 0xb61aa6aa0aa0a05a00a009c29c09449409408c48c08c08448408408408407a57a07a07a0762459158121047040002000 0x95400094ce3b13ce36134e3412ce31018e2e014e3b144000934e3312ce30018e2d014e3914ae38146e36144a8513c001818e2c014e34144e3313c000924e2b014e31144e3013c001934178014e2e044e2d03ce2c034e2b02c00181ce2814ae27146e4125ae3f256ce115ee3e15ddaa146e3d145da3144e3c13ee3a13de3713c00093a000936e35135000934a83132cf312ee3212d36701de2f01a001819001818e2a016e29015e26014001811d6845edd545ad67456df8452002b5adaf356cdd34e002b4d000a4d002a49000a45002a41d3f15ad7215600294e00294d00293ecdd13900293200293116104d0018490a704500184100292ce23458c06358002b50002948a8214000093400292ce21244a85234 12 4095 5 31 11 2047 24 16777215
def cc_3_114 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e046063011808c042121010808404105f06f02760bb01d80ec07603711b805a12c01408a0048224011048804401048410200004 0xc5003135ce5c238e5b134e5a034000a4c000b5ce5625ce55024d3124400095ce48144e5135ce5034ce4f238e4e034e6245ece045de6135eded35ddec35c002b59d67355e59352002b51e5f34ee5e34de5d345e59342000a5de1c259000a55e58251e57239e5423103215d00295902f155002951e53149e52141e4d13dd30135e4c05d0018598fa0550018517d703d692035e4a15ce48144e4815400094c000924e3e26ce49264e47154e4614c002944e4513cce012ce44018e43014d6d144e3913c002924e28014e4015cd50134e3812ce27014 13 8191 6 63 11 2047 24 16777215
def cc_3_115 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a61a6071b6e16c16a15e65c15c05c05c05445215205015005004a34814804614601b61a01a018104a021020020001 0x2b5ccde45ee3e45de8435de83355d6834d002b49dff345002b41000a4de82249000a45e1a241e8115ae80159e7d156e7f15103214de7e14a002949002948e7d14602f1450029419cf04d001849e7c045001841e4a15400094c000924e7a26ce62264d33254e79154e7813ccde12c031144e75348e74244e60144e73044000934e70034e6e348d11144e6d04400094c000924e7645ee72452e71349e6f341e6c24dd33245cdf156e62155db7146e6b145e6a13e00093a000936a87132cef12ee6912d7d904d69304536a01d001819e68015001811d31244e6646c002c60e6545c002a68ce2264e64258ce116ce62158e49150d3014400095ce6035c 12 4095 5 31 11 2047 24 16777215
def cc_3_116 : Nat → List (Nat × Nat) := unpackCursorV4 0xba1b62b60b60b03ae1ae0ac1ac0ac0ac0a6371b70070070056d5224a44a04a0424195180180069041040040021020001 0xe9f140ea024ce9e024e9c25ce9b150e94050002b40e98250e96350e95250e9415cead45ece345deac35e002b59eab352002b51002b50ea934eea5342ea425eea2252ea1239e9d231e9a15ee9915de7d14ee3f142d72136d34135e1712ea89122e9705ee930527da03d69803536d01de0b015e7f26ce5226400295ce47154e9114c002944ce313cce012c002928002924cde120e90018e8f014e50154e51144e6e14ae4f14600292e00292de6d04ae4e04600281e00281de8d45e002c52002b4a002b49e8c348002b46002b41002a46cdd245e6c15ae4d156002946e8b145cf914400292e00292d00284d00284a002846e8a045e89044e8746cd3a45c002c50e86268002a58ce2254e7a168e3e160cdf154000c54e40144000954 12 4095 5 31 11 2047 24 16777215
def cc_3_117 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03e03c0704e01c0370ee0dc1a0f40680676c8190320412800e1144280484901202402904088004600400000 0xea8144ebd348d76244eaa144ebc044eb9034eb7348d6b244eb6044ebe45eebb452eba349eb8341e8125ee8625de64255e41252d3f246d35245e1923ea8a232ce2156ead15500294eeb514deb4145002942e4112d00292a002926eb31250029247db04d69a04536f02de0c025e6646c002c60002b6ceb1360ead258d34244d1316ceb006ceaf060002b5ce9c15c002a5cea3250e9805ce96050eaa35cea835cea7238d52134ea6034002a50ea3350e9b15ce95050002a5c 11 2047 5 31 11 2047 24 16777215
def cc_3_118 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0288a9c1a682961250294023867469c827201bc36f01989650590164018c15b216425804de13508d013400c433100c4025303970a1000a 0xce446cede26ce78260dff16cce0168d67164cde160e8315ce5d154daf144ebd24aea7246e7514ae5c14600292e00292d00294c00292ce7414ae5b14600293e00293d002a4400292cebc14aea6146e7304ae5a04600281e00281dce445e002c5d002b4a002b49edc348002b46002b41ebb25aea5256002a4d002a4a002a46edb245eda244e7215ae59156002946ed9145dad14400292e00292d00284d00284a002846ed8045ed7044a6714ce2113ca8513c001818ed4014ecb458002b5ced5354e2014c000944e1c13ced3138ed2134a87130002924002a40bb4248eca358002b50ed0238ecf234e1a13cece138ecd134a83130002b44000944bb4134ecb45a002c56002b5eeca352002b4e002b4deba25aea1256002a49b1a241c0623d002a3a002a36002a35e7115ae57156e2314d00094a000946002945c0613d00093a00093600293500093400292e00292d55b04d00284555a03d002835001819001811ea0254e5614400093c00193c001818001810eb914ae9e146ec412eec3122e7004ae5504600083a00083600182e00182200281e00281dec835e002b52002b4e002b4deb825ae9d256002a3dec7235e6f15ae5415600094a000946002936ec613500292e00292d00283d00283a002836ec5035ec2034001819001811d3a45c002c50ce2254d0c154ead364d35354e8026ce5326400295ce79154cde12c002928002924ce0120 14 16383 6 63 11 2047 24 16777215
def cc_3_119 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0097c0af805f00bc057802f005b06b601680ac815900b2016402b035600ac014c1a940bcac24aa48006850d001a0034006800d0017062e005c00017 0x2b4e002b4de6d049eff041002b489d4344efb05c8ff050002a4c871244ef9128002924821028ef8024002b48ef6344e6d048002840ef335c002b501fb25cef225000295cef115000284ceef04465903cd7d034eee02c0028240f634c002b4f002b4b002b4a002b47efe346002b43efd24fefc24befa247ef7243002a3f002a3b002a37002a3300294f00294b00294700294300293f00293b00293700293300292f00292b002927002923ef504fef404bef0047eed04300283f00283be890390028370028330028316bb02f2c902beec02707002300281f00281b002817002813002c5f002c5b002c5a002c57f41456002c53002b5ff3e35e002b5b002b5a002b57f3c356002b53002b52002b4f002b4e002b4d002a5f002a5b002a57002a53002a4f002a4b002a47002a43002a3f000a3d002a3b002a3a002a39f39238002a37002a36000a35f38234002a33002a31f3115ff2e15bf1c157f0f15300294b00294ae88149002947002946002943002941002937002936e2413500292f00292e00292b0029270029230029229d205f98f05b8fd0578a705300284f00284b00284700284300283f00283d00283b00283a001839f05038002837002836f00035eeb03400283300183100282f00282b0028270028233bc01f28501b0f401706e013002c60e45258ee9254002a40e8416ce5e164d6815cce0158ded154cde150ee4340d0314cee304c002c5e002c5dee7349eca341ebe25aea9256d3a24dee624aee5246ee2245e8715de7615ae5f156e65155d3a14de7614aee1146e66145dec14400292e00292d6a004dee0045 15 32767 7 127 11 2047 24 16777215
def cc_3_120 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f026c48a461067e19f807e01e847a01d847601c847201c806e118cb63018c063018c063017465d017405718b6a2d00b012c009860098000 0xf1f238001a34001838f1e034f2d46c002c60dfc36c002b68d67364002b60f2c35cf2b354002a6cf29260f27238f24234d72134f2006cf1d060f09038ef003400294cf19144d7e13c002934f14018f12014f1614c00094400293cf18134001818f11014f19238f18234f08038eef034d7e238f16234f07038eee034f14238001a34001838659034f12238f11234776038d7d034f1b348f1a34400295cf17154d7c144f1513c002934f06048eed044f13018f10014f0c35c002b50001a5cf0b250f0a05c00185000294cf08144f0713c001934001818776014002b4f002b4b002b47002b43001a4f001a4b001a47001a43001a3f001a3b001a37001a33f0e14ff0d14bf09147f0614300293f00293b00293700293300192f00192e00192b00192700192300192200184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181b001817001813002834001b44f02238000a3400193810a134002834002c5af044569d835ef0335a905356f01352002b4e001b4a001b46002b42000a3d002a39000a35002a31e8a14900294116313d0019390a71350019319d305e99105a8fe0568a905200284e00284a00284600284200283e00283d00282e00282a0028260028222c901e28601a0f5016070012 14 16383 6 63 11 2047 24 16777215
def cc_3_121 : Nat → List (Nat × Nat) := unpackCursorV4 0xac76b00926a4808c1982c36a8cc33204c803200c02300090c22088801a205841504501140040410002860a00280041810004001000010000 0x2c5e002c5d002b5a002b59f40356002b51002b4d002b4a002b49002b48f40346002b45002b41000a4d002a49000a45002a41f3615df2c155d6814d198149dfc145191141e8d1390029319d804d001849f3f045001841002c5e002c5d002b5d002b59002b55002b51002b49002b41000a5d002a59000a55002a51de315d198159d67155191151f3514df2b14500293a00293600292e002922f3d05d001859905055001851002b4e002b4d002a3d002a35e6e149f3b141002b4f002b4b002b4a002b47f3a346002b43002a4f002a4b002a47002a43002a3f002a3b002a37002a33f3314ff3014bf27147f1b14300293f00293be8c13900293700293300293100292f00292b0029270029239d504f99204b9040478aa04300283f00283b00283700283300282f00282b0028270028233bd01f28701b0f9017071013000b4f000b4b000b47000b43002a4f002a4b002a47002a43000a3f000a3b000a37000a33f3214ff2f14bf24147f1a14300093f00093e00093b00093700093300093200292f00292b00292700292300184f00184b00184700184300083f00083b00083700083300182f00182b00182700182300181f00181b001817001813d0335cf34238ef6034000c54002b48f34344002c58f37454f3636cf35364d6835c002b58de3354002b50f33238f32234f0e038ef5034e6e148002940f30348f2f344d3f244e6c158002950d42144f0d048ef4044f28238f25234f0c038ef3034002b50000c50b5b238f2a234f0b038ef1034f2835c002b50002a5cb5b250f2205cf1f050000b5cf26350f2525c002a50f2105c0018501fb25cf23254f22128f21124 14 16383 6 63 11 2047 24 16777215
def cc_3_122 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1015816b005306a60142168404d869b0136025434a8095011e1a3c047808f01121a2404480830d06020c041807e0ae0386ea8d801806025c0008000 0xf5e0447a801e000a0d107e058f4901c01c82e3d70131e9e078f4c03441f0163d20071eac098f530447ad01a20f40b1e8e038f5504c7a90223d380f1e9606882402c7ac00e000a530326288f5613c000c9a0006061eaa02800294c0c98a23d4c4f00032680018187a900a3d40531e9e28819213c00049a0006061e9c02800294c7a60a206484f00012680018187a580a3d24531e90288f4713c000c9a002c051eba4b8f5b2547ac9260006910003250f5712401c0363d50171ea20a8f4d04c7a502220f00f0014058f4601c8ee22fc76916e3b08af1cf4538e39afc714d6e3866af1c13538de9a7c6f0d2e36668f1ab3438b792fc5a89760964b703325a8d192bc61895a2e04aaf0f24f747125b4f091da08486c0723f5f391dae688dd63646716f15f8b60af45a85762d229e00294e8b18a6c5745322a6296e2514a8a90a3c4f851a26e28b1011448798a1800a50a1e027f0da13e86309ec2404f210027600093a83f09b80024da0da26b066134828899aa344ca09625f04612e819896a82017d3260b69070574558299f7413cf440966d504731382195700fca5c0764df03723e0198ef80bc5100560fa027039011c09007c6ee03b01c01b7fe00d0006065fda030fe80177da80b3ebc055ebe028f45013000c08bcecd20326288eff04400162f000b175e866bc002b5d68b9ae3d00d38005684002a3a00151cbce88e000546c002a317360acbd0854400526cdaf135001497000a48800507a00283a00141b3c100d5dfc068002b5c 15 32767 7 127 11 2047 25 33554431
def cc_3_123 : Nat → List (Nat × Nat) := unpackCursorV4 0x9804c02601300941402a0010008004001d0ce417203901c80d836a0b501a80d01621b101880c406203101688b405a02b0950202a 0xf7c481ef6503e15a7058b4df8449df0690be08a77c0142f7f27befc4d7df4277bd042f78099eee113dd81e7ba8340b1058003072770a235f14cf70281edc0c3db0127b6034f6e289eda0f3dac1a7b3b48f666809a44f3d94987b184cf6208872c553eb1a7fd5b4bfaa68ff48d0fe7927fcea4bf9c48ff3290fe611ffcba3bf9246ff1e8cfe38a7fc694bf8c295f0c51fde4a37ba143f1027fd1e4ef4f49be82933c0825f7d04aee6c93d8e123f7309f32812c310238c5843f7207fee20efdbc1bfb5033f6905fed00afd9013fb0823f6003e51206c30c0bc8f813 13 8191 6 63 10 1023 23 8388607
def cc_3_124 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7c0b9b8b8aaa8a8a8a8a8a88c88887a71695a58585858582720201210100200 0x1f46d23e89a27bf954fa1291f40513e7c2405b844f7e289f364a3e68927cb14cf95281f28133e4c207c8828f9004815e513e152a057946f8528bf16d73e29a87c4a5cf884a1f0a523e1c2e013050f81281ef8103e05207bd840 8 255 3 7 10 1023 23 8388607
def cc_3_125 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0570288d440a2051028813059803071800c005e0af0160622410008003041800c006003001800c0060000c0000000000000000 0x160a173ef8267de844f76079f360b00060e7dd84cfba089f720f3ee01a005824fe34bbf6e96bf992b7f2255f8e0bdfc6177f88277f084dfdf099fb612bf68237ec845fd5089fa210bf401f7e683dfcb079f8e0ebf181b7e1835fbf069f780cbe34177db82df8c059f6c07bd180e800c1c178028005533ec4a20a2014fb44b5f66958338af000d5a001aac39854800aa77d914a6d928c0055095789f00053a000a6df604c803c97000d2a001a4c05c48a76c2f4ca05a0c40ad158149f78273d204a6d608cc521095741f29803a4e006c8fc0c8e541714482a0c304c0e6088de00f00501dfae291f5a513ea51c7d4234fa7271f4c4d3e941c05c834 13 8191 6 63 10 1023 23 8388607
def cc_3_126 : Nat → List (Nat × Nat) := unpackCursorV4 0xac562b1359841a010080391c0e0702d960b058235107a3c1e0f05528140a026100804004 0x3ddc44fde0f3f7434fae0b3f701cfd8173de04cfce0f3f1034fba0b3d201cfd8537ee94afd751bf5945cf5173de04cfd40f3f4c34fa70b3f481cfcf133f3844f750d3ee42cf47073ee54afcc51bf284cfc9113dd434fa10b3f201cfc2173f144cfc4113dd83cfb80b00061cfc2537ee14afc151bf0145 9 511 3 7 9 511 22 4194303
def cc_3_127 : Nat → List (Nat × Nat) := unpackCursorV4 0xde06b12837400a005002801400a00500250d2809404a025012808831ca0e007003801c009924c01c28e005081c30e00214100002 0x7ff9447ff13c000d2405881480ba5d7fea5a80d25680c2557f995e80b95d80b14e80a94d80a14c80914a80894680814580714480614280593e80413d80313c000d3a000d36801935000d348001327f912e7fe92d7ba0167db0150610147fc238000e347fb9387fb134000c387fa8347f8b5c7f8350000e5c7f7a5013985c000c507fdb4f7fd34b7fcb477fa343000e4f000e4b000e47000e43000e3f000e3b000e37000e337f994f7f914b7f71477a314378993f74813b69f137683133000d2f000d2b000d27000d23000c4f000c4b000c47000c43000c3f000c3b000c37000c33000c2f000c2b000c27000c23000c1f000c1b000c17000c137f615c7f59547f514c7f49447da13c000d2c1bc01c7db0187ab8107f385c7f003c7eb8347e602c7e08247f285c7eb0447e00347c282c0058547ec0447e10347bb8447e783c7e28347dd82c7a481c7dd94a7f0146 13 8191 6 63 10 1023 24 16777215
def cc_3_128 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8315a629095250906318c1f47c1f06d1b059560509403d4f03c0f0294a020880200441004001000 0x81014c80f94480f13c000d347ac014811a5c811254810a4c000e4480e92c7db124000d2006502480d95c80793480392c05781480c95c000d547a414480513c8029347bc0147a414480993c000d347e90147a494c80493c8021347ff92c7bb8147ff94a8079467a494c80693c000d347fb92c7ee01480514c804944000d347ff12c7bb0147ff14a80394680294c8021447a393c7ba81480114c8009447a393c7e4014 10 1023 4 15 10 1023 24 16777215
def cc_3_129 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc5bc0b82b80b80b80ae5ae0aa2aa0a247766e46455a55245204664604603873803802a72a01e600f000000000000000 0x81c93c81a9340c99247ff8187dd0146a814681e94581d14c81c9440c91247ff0187dc81455094681b94581a94455113c0005247dc014822a5682225582115e82095d82014d72094a81f94681f14581e14481d93e81c13d81b13c81a1355591320cc1260c89250005241c981d7fe81a7db8167da0157c60147ae14481493c0015347bc0147af14c81413c81313450112c7bb81481714c816144000d3450092c7bb01400154c8159447ad13c7ba81400154c0c994481713c0015348100181be81400154c0c994481613c8159341c612c80f8181be01481494c8141440c913c0005341c292c80f0181bd81400154c8131440c913c000534000c181bd01481925c818a5481824c817a441c9a3c1d816c81695c81515481394c81294450013c000d2c80e8281bc0247ba014 12 4095 5 31 10 1023 24 16777215
def cc_3_130 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe7be0be0b26b20aa4aa0aa09e69e09e09e090772f7017006e16c16c058a5805615414c419a1040a30a0081080004000 0x154c0c994455213c82f93455492c8008187de81482e94c82e14400053455112c7a38187bb01482d14454e93c0005247cd81482c14c82b94454c93c000d34000c1800581482a94c82a14454a13c82993454812c000c1800581483225c831a54551a4c830a4455923c58216c83015c82f15482d94c82c93c00052c8000287de02482b01882901482515c81ea5481ba54820b6c82236482826482496c82795c82715482694c8261447f90187c681482515400055c6b694455113c00052405881482125e824a5d824255823a52671a4a69fa46531a3e58ea3201795682415500154e67014a6db94600154257593e00053a00053655b1320c892e82392d00902d07d82500781d000c19071015000c1182195c6a813455092c05781481e94481b93c7c28148219446b694481d13c0015247dd814 12 4095 5 31 10 1023 24 16777215
def cc_3_131 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe47f03d89ec0f01f50f889c40e206d136819c6ce067033818c4c60486e401200900421a100f452b415008882c6160061400c000 0x155c83f95455314c83713c000538830930000c187e301483e95c83893455092c7e081483d95c8381447e00140005548391447e101483414482e93c8028187e281483414483b93c000c1883b01483915c00154c82e13c81a92c8020187e201483914d81a94a83894683814583ca5d81a25a83e25683d25583615e83c95d00154e83c14d00154c83a94a83a14683994583794400154283713e82d93d55013c82612e81a12d81781d80181a000c19000c187e18167f48157df814000c11835b5c00175000065c56225083505c000c5000154c8341440c913c000c187ba81400174f00174b00174700174300064f00064b00064700064300063f00063b00063700063383614f82614b83494783394300153f00153b00153700153300052f00052b000527000523000c4f000c4b000c47000c43000c3f000c3b000c37000c3300042f00042b000427000423000c1f000c1b000c17000c1383294482e93c82c01882a81458315c00154c82e13c82d12c82b81882a01400154c82f94483113c000c1882981400154c0c994455293c0015348010187df014 13 8191 6 63 10 1023 24 16777215
def cc_3_132 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80720b415a00ce0e7033819c0ce067031898c0c606109bd4c855832c0130c98040320010006863401a00a0c5002800e1801c000 0x84fa4084f14081bb4e55134d85324e852a4285214e85114261193d85093585004e84e84255c95484bb4884b34026613c84a93084984c849044861b4f86134b860b4785db4365824f66424b85d24785c24385ba3f85b23b858a3785723385694f82694b81b14a85394784e14682d94378a93f74893b6a013768393360492f84d92b5cf12784d12350484f4ca84b4840474568433ef83f3d283b36b83731503384c82f84c02b84a0278488231df81f14501b07e81703a01383294c83413484492c84301884181484694c84594483113484412c84281884101400154c0c994484693c000534000c187e501400154c0c994484593c000534000c187e481400154c84494484413c000524000c187d081400154c84314484293c000534000c1800581400154c84194484113c000534000c1800581400165c847a5484724c0006445ee16c84615c84515483394484393c57e12c000c287e3824842018840814 13 8191 6 63 10 1023 24 16777215
def cc_3_133 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0a699989190909090909074707062595858585858272012101002000000 0x53c23886023485f93885f13485e83885e03485094485c92485a94c85a14085984c85904085802885782455094485635c855b505eba5c85525081b94885485c85405085194084f840851a4084f040 8 255 3 7 10 1023 24 16777215
def cc_3_134 : Nat → List (Nat × Nat) := unpackCursorV4 0xd02660b3018847d23e01c8ae406e13605b00c456202f09780bc0542aa0128a940461230118078504e02001000020000000000000 0x542a4000054c86f84c000c40850a4453114c86e24800164000623000052c875b5e66435a85d356875352874b4e87434a872346870b4253425e00065a00065653225200164e87024a86f24600164257e23e551a3d81d95a86e95660493d5f49395cf13555c13100052d57492900052555b1212af83d29883927183523f8312af02d000c2986d825000c2186c95c86913c8659348038187e601486b95c81b92c0c915482e14400153481d12c8050187e781481d14a86914682e14400153486292c86801886781482e94c83413481c92c8048187e701481c94a86594682e94c83b93485f92c86481886401486aa5d81c25a86c25686b25585695e86a95d86a14e86994d86894c86714a86694686614586514486394283713683393500053482692e81c12d81b12c81801d80401a8108198030187e68167f50157e58147ac811862948862144 13 8191 6 63 10 1023 24 16777215
def cc_3_135 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cb1820340074ce81a33405ccb81431ae3406808c910220440880b6106200388700e01c01a03006000c00000 0xc994482e93c0015347a48187bc01400154c87e9440c913c0005348068187ea01400154c87d9440c913c000534000c187e981487c94485f93c0015340005247fb8187d381400154c87b94486493c000d34000c1800581400154c87a94486413c001534000c1800581400165c87fa54863a4c00164467a16c87f15c87e14c87d14487c13c66f12c8060287e882487b01887a01487915c87895484714883714455194000053481d92c8058187e8014877b4887734484414865614487684887604400063454e92885c92400163485a94c87394087304c872840542a34871828871024 11 2047 4 15 10 1023 24 16777215
def cc_3_136 : Nat → List (Nat × Nat) := unpackCursorV4 0xac05602b015809e3cf026853409a04b0a5812c09604b025812427e53919c02e007003801c00d43680b401a00cc160186a8300006 0x88fb5c675b5088f25c88ea5081e94888e05c88d85088b14088884088b240888040888a4088814081eb4e6b6b4d88ca4e88c24288b94e88a94288a13d88993588904e88784200154c82e13c8341346b692c7a40187bb81472415436014c88414088303088202488203488314488283c88183489ab4f89a34b6d23476e7b43897a4f89724b896a47895a4389523f894a3b892237890a3389014f82714b81e14a88d14788714688694378b93f88613b6a093788593360512f5f512b5d212758f12350504f4cb04b48484745784388503f88483b8838378810332b002f29902b2740272400231e001f14581b07f01703a81388014c87e93c87d93487c92c87b81887a814 13 8191 6 63 10 1023 24 16777215
def cc_3_137 : Nat → List (Nat × Nat) := unpackCursorV4 0xea4e80d45d40c44b83b8049c4804414404404404404402872802412401c21c01c01c01c01c01c00c40c00c0042001000 0x1ad08bc002c5a00162b37e114a2a26bd13435a6d21ab4530d49c7a69ccde34d000526c38092400148b14a2418a491ec5208e628846b14123181f8ad450055800529ace01490014a2b3bc505e2e27ae471396a089ab4204c627e09a00184936c8228006104fc207a7a603936c01a98b00c627a2b90cb12c838892403c061fae02913b15c83809a40f44b1fac02819315483909a3f600522724bb03e25a89e12b44e89562402bd13915d89c0a743f85340052990f113e86609ec3284f211e27507f13683989ac1bc4d20c626504e12e81f096c0f04b206203b01001a81100cc038061fb202cfeb0157ea80a3d6c04626c2891333485349a2445055211229113214489882444c011222628905a12889609244a053224e28112604c892820448c0a2244048d50144 12 4095 6 63 11 2047 25 33554431
def cc_3_138 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0350a258b2c0883be19d08e80683340168e78f2a4920c900480240120060c3001218900402200100080018a0c00600108080001 0x728b5c00175000165c8b0a508b005c8af85000174f00174b00174700174300164f00164b00164700164300163f00163b0016370016338b114f82794b8af14787f14300153f00153b00153700153300152f00152b00152700152350584f4cb84b48504745884300143f00143b00143700143300142f00142b0014270014231e081f14601b07f81703b0138801448ad93c0015348ab8188aa8148ad94c71d9440c913c00053471c92c8098187ef01400154c71b1440c913c000534000c187ee81471a14486293c0005247d70148ab94c71894486813c000d34000c180058148aa94c71714486793c83b13471412c000c180058148ae25c71ea5486724c83aa44720a3c73f96c8869548ad14c8ac9448ac13c00152c8090287ed8248ab0188aa01400155c89c14c71e94887f94086693c83a13481f92c8088187ed01400074871a14889b1448a82388a7a3487c9386e41348a70388a683453aa44000c288a582400064c53ab4089414c8a39408a304c8a28408a18288a1024006b44 13 8191 6 63 10 1023 24 16777215
def cc_3_139 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0f26e66e60e60e60e60e60e60da6da0d81d80d61ad598a9619416d46c052d4284203a43a038136101b000000000000 0x4604d723006a117f25c8bf12845d01722e40a116614c89d8a2435c4f20f62690190187f280a45ecd3a2f468517924e8bc12145dc13a2ec08517405c8b90ae461517a3088a518335e8c11a945ac97a2dc4babeb23a5d311b45f457a2f82bb17515c8b28a6c4e85161ac27b07a13582409741104b62e60bd17105280c00d3f9005a0824d116b26482292a45885322402890ad13c83609a41084b1fe6030f8e0140004aa0002d703228bd16e45d6b41a6800ad25bfe68a002b41000526ac2492400148aa642418210ad41245662da2ad16e1518b68a300bc51419c09a0018490e782280061062d64ad0502550190ab06445540012a916414d89c8a2c3544f60f226b04912e820896c05c069fc602d15c15889c0aa000a541b542890d413c00149a4058061fc402916815c6a809a43484b1fc002916615c0014aa45909760804b51672568b292ac58857a2c82bb1381468868a2b68c5121e427d0d313d86889e000a4e800526d07813500149a41904ca09e25d04012d81900ec05406a0460330140187f080b3fb0055fbe028f5d011 12 4095 5 31 11 2047 25 33554431
def cc_3_140 : Nat → List (Nat × Nat) := unpackCursorV4 0xa66a039a39a09819809808697a67a07817807807427407407216666605e458352350144609e061041021001000000000 0x119f3508cc0ae44544d21442591890507c000a2988512228268f7f01488989a42844b1efc0290a31408cd92e466894223249919915c8cc0a842885023180b91880507be82645a04f227a2690d912c83e892406c061fce0291921408c9120463c10231e28119524e8ca121464c53a32228519004e8c70214630171efa09911202485000e44444d213e258f7c01488809a42784b1ef602909e1408c51a846249423102b910f13484e8963de80520888bd04745d8d11af4684d4a3404bd19e2528ce926c67091632e2bd19615d8c68ae45b453a2d629b16713d71f89d45004da27826b10e13486e89743604b613825907c125558091462c17a30e0a439101d80d00d3f98059f6602af790148c08ae46005722fe2b917e15c 12 4095 5 31 11 2047 25 33554431
def cc_3_141 : Nat → List (Nat × Nat) := unpackCursorV4 0xb12a7a9da9769168c58c08668068007a66ce6c06666246205c65c05664ac4463e63863262c626620611f0d4076034003 0x64cd1032447000295c8a48aa000253237e2911be1440004a043a44f00012680018187cc00a000a5722902a90e814c0004a243804f00052700029345418980006061f2e02800293c89409a42d44b00012480018187cb00a000a93228e4890e723c00049200060a1f2a048002b400c91200002531f280980018400014a629d4510324278000934000c0c46e0051f2809800184400141e45180d21cc0580008240014a645145121ca278000934000c0c46d40523764b91ba2508dc8ae00025600012a91b71500014a645105121c82780009348db02e46d0140003030f920140004a6064c51150a278000934000c0c46c8050326488000a34000c143e4009000529914314487189e00024d00030311af01400142645081121c40780008348d68163e400900052b91411548708a600025100052791b11388d809a000a4c235c0711ac034000c0c3e3c05223e298e5114485609e41ac4d1fe2030f8b0140014a633ac5121562780029347f800c3e28050001298bd714400149e44784d0003030f890148b08a64474512154278ac41347f780c3e2005223e6b8002b5000052e42a8941f0e0b80018507c382e09cc1522c007911c03485481641a80922be29911b14485409e00064d00030300260148d523646a51823506d91a73608b592e411096234c2d915e14c88d0a2429c4f20d22691a506c8d20303fb8061f0c02919b15c88c89e42984b1f0802919f2508cd0ae44604d214a25918a0507c180a46645721482691171247c100a44584d2146258f81014 12 4095 4 15 11 2047 25 33554431
def cc_3_142 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b7401250649818c0f1606103bf067e00f019c8339006c0cd8019832b105600a019283220644007c18e03139126023e1c7808b0812080c301800006 0x4a9917e5408bd04645d9e71afcf30d7a7906bb3ae35c9d21ad800ad6673e6aedd83559cc9a9ce54d480056a33933509c89a7ce34d2e71068f37b3439bc92fcdc09780014bb36f25c9b092db2149666b04ae000a559a7929ccec94a66c4a330b25097c927cbcc92e5dc48f2eb24397191fcb7c8ee59a46f2b923395a0afcaac57a2d82bb2b414f9558a74a9852e5402931a31438c30a145c0505e3827eeae13b74909d357c4dda8626cd0913361e897b02c4b97d8256ba912759e091ac7c48a5360bf27905e93a82ec9101724640b600185991002b86b015642e0a71ee052000c28c77c14141809e99804b486023a2cc10cfc407e7a703b36d81b98b40ccac205e53302b276813920808c7a603e3c201d14680d847405c20002a0770136ad0a644d84d2188258fad0148ac12c4774951ad02b80029580014aa337854000529915114486189e000a4d1ff6030fac0140c99a2000a5722682a91db14486109e000a4d1ff4030fab0140015a847645b0005298da414486089e000a4d1ff2030faa0140014a645405114f02780029347fc00c3ea405000529914f1448eb09e00024d0003030fa80140014a6372051217c2580029247fb00c3e9805000529914e14485e89e00064d00030311d301400142645341123a20780b903485e016000a0923ae6911d534487c12447509100052b914c1540014a63378521bf028800294085d89e000a4d23a40911d00447fa00c3e900500052991ce14487789e00024d0003030fa30140014ae29a45521dc278000934000c0c3e880500052791321346560960002490003030fa00140014a644c45121da278000934000c0c47280500030980b704400141e44c00d21d80580008248e6a2c473115233a4c90872588e592a00025715f82b0a681540004a8000a53225e2890eb13c00049a47241623900a80018187cf00a00028d00052b912e1546640a6000251238c2680018187ce80a06489423384a91c416c0014a644b4512174278000934000c0c3e700522582890b913c6188963e680520b24711c22340014ae44ac5521d429800094453209e00024e0001268afc130000c0c3e640500052981931440c909e00024d00030311c0014 15 32767 7 127 11 2047 25 33554431
def cc_3_143 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40ea23501a80ce1e607301980cc0660308b7c2be05f02f81685730b901c80e407203709b80dc06233101880c40620310160a02c 0x30385323f629d18914274a89d35144da3fc25cb211221e200ec7c00540036b91fc2508fd8a800065700038b91f825c8fb92847d85723ea2a000195008280a47c8d723e26a0001a5c8f812804141723f28bd1e445d90b1af4854d764286b92113599071aac834d4a4186a320a35090392f00069740034b9203259000d2ac80094a3fe4a31fd2508fd0af47945763f429d1f91498c38a145c4505d26274d441366060972c8048a3e80bd1f305d0d682e0f0c0763de02b1eb15c8f50a847a08e00034691e71386a389a00060e00520691e335c8f11a800069723c24a000605c8f69a7c7b0d2e3d268f1e6343000d27800692c00348e001a43000d1f80068ec00346e001a338f28a7c79052e3c028f1a414378e89fbabc4edac026ed0a133000c9780064b8003256001927000c91800648800309e00184b000c23800610c00307e00183b000c1b80060cc00305e00182b000c13800608c00303e00181d000c0d800605c00302a001813 13 8191 6 63 11 2047 25 33554431
def cc_3_144 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a708e10420841081eab1c5a8b414a2905209512825040a6d4c1980210400800c4180300600841002001a803 0x1e2896040c49022a0483c412c08109204500924386b921b350000d2e48689424320b921f46c90f2300006db243a6c11f316c000cb448605907862581011240d703600440b02260491e235c90492e48089423f00b8c1212e5918910f180763e402b1e234c90991c00068d24240691e335c000d2e48409423d62b920f05c8f19ae48209724024a11fc15c8fb82e3a58521a8c288d471348fe0a74628509d2c27520b1366088972c8848878a03b1f10158f09ae48249724104a11f605c90312648149123c24792040249011ae4804d400034b91fb15c8fa82e30404f1642260001920 11 2047 4 15 11 2047 25 33554431
def cc_3_145 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0169ad05a0a8d502a05409cd3827048675cd19732e0548a812aa503ec7c0f8196320640aa1502a041417002 0x189ae000ad400034b923f25091f02e00061400626b8002b50000d2e48f09424760b800185091c9ae48e0d400014b803025091b82e000614246a6b8002b5000052e00c09424680b8001850921a3649091800036d92413609200b600065801960c826e05491e82648e811246c0792330344b601247800700056b803135091292e488c9403660b921c0500189ae000ad400054b92222500d902e486c14245e6b922b25c91492847e017245a6b8002a5c91412824505723ee0b803035c0005a848ac9700054a01b105c000c2848a4d724506a0000a5c01812806c01724340a122635c91292e000a9423ec0b922335c9111a800069712262b91f505c000eb604851b24626d92303609171ae48b0d424544d922726091212e48849412242d91f406c0d782e486014078c258116024 11 2047 4 15 11 2047 25 33554431
def cc_3_146 : Nat → List (Nat × Nat) := unpackCursorV4 0x90048023051808c046023011808c0401a00100080040020010008004002000f047803c01d04e4172039008d0344122051000a000 0x92f13c92e93492cb5c15ab5492c23892ba3492b03860a834927b5892735092683c92603092515c92495408fb4c93a34f45ab4b1ceb47187b43939a4f93724b936a47935a4393523f934a3b934237931a3392f94f92e14b92d94792d14392a93f92a13b92993792913392892f92812b92592792412392384f03c84b4f284718704392303f92283b8fa0378d283379002f75802b6b082768582361f01f5f681b5d501759e81391684491c83c91a8348f181c91784491c03c0014348f101c91f84c91e0449130348f081c90c85491f03c91d83491b82c91a024 13 8191 6 63 10 1023 24 16777215
def cc_3_147 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05d02e036c1b40b985c02e006a1938890244120090008003c11818c006002821400a005002801400a005001060800400200004 0x10525c00312e00181723c08bd1f345d000e2e49e8d7a48a6bb29a25e94c92eca6097252a4b32922559489294a4094651c4a128b15e9450aeca2057250a2b328215593f8a949f85464fa2a127b05e92302ec9f013878e08527b03e93d01cc62c0ca2e6062e9702a6a4013304c07964802416f05c00152649dc9102ac04800f45d000e2c80391540038a26e035d0015acc9e0d540056a2000a5d93b12c8002954ac64a20ce15d000cac87445540032a21af05606582a8c3c13933209490d04645a8211f8c0f8f520746dc03631781915880b8a6a0544ee0262420110c3807851c03411e01603c80924380724e44b127012493812649c8d724e225126f1243e901449b00924ce4b82e725493309449944924c8050d4902493111c49848d097c071260034 13 8191 6 63 11 2047 25 33554431
def cc_3_148 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8360d82ac99260982609822488220791a4609805114050104388e0308c030084200801104010004 0x3ad929f36c94f1b04a749b25384c011215c0088a849001a035e0c91f30601e380e04100523c68b91f725c9468ae4a0454241e4a91f723c94b8944a584924248b91f825c94a0ae4a4c5423c48b91f825c9460ae4a00541d30070d4902474c0154a3c09982c03cb26012000e2e47d497251a2b928c15060a81a2c9404164a055289026000caa4a1c4f250c2691f512c90222e4a109725064a11f615c8f0a2e4a049725004a11f615c 10 1023 4 15 11 2047 25 33554431
def cc_3_149 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe6be0be0bc1ae78d18c08c08c08c078a7617037006e16e06836806804334204204204202ea2c12a1281261260013000 0x12c135c0015a800029725804a12bf05c000c283a7c0e257a6b8002b5000052e4af09424942b92bb15074f01c4b311b00058c0000b6c9659b04b289b00054d12c82640015304b1897258a4a8e9d1489618944b084924900d800186095f0144ae8092092ad905045c95c1b64adcd8256c4d92b52609508ac45ac54248c0d91e50600189ae000ad7255e2a11fc0500005ae00c0d7255e4a11fb050950a2f410917405e6bc03235d0005ae4114d3a2d669b2b325e95912935708f656246b2b015e9570a94ab44e583426327b05e8fd02904480f655806b2aa46c954a304aa0db254e6c104226c95092e411094208a25924506c8f203000c45700052b800095c0180ae4a9517a5488a52a335e9511a94a8497a0924baead24a6af12330f08f967646402f15e0cc0ae80025720a025d04412d93d02f47e41487a405a11c025 12 4095 5 31 11 2047 25 33554431
def cc_3_150 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6135a3b4347e8fc1d2ba0740d19a03405aeb41682d04ec63cb11151a83403b0700860c41801200200000000 0xad314ce68803023800051a00060e25bc068002b4001811800024c165824124e03c000c18299cd225ae2612d403c9688184b645325ac2812d304c9680200002d700054a12d915092682e00061425ae6b8002b5000052e4b589424980b8001850000dae4938d425a84b8002a500004ae4b4c5416560212d135c0015a800029725a04a12cf05c000c2800031b25ba8d0000c6496e2304b6cdb00056c0000a6c96d1304b605325aa280b2a12092583600061825a40992ce0409608144af409258e4b8a7b2349620944b000a257804803134c000526492813000308003135c0005a800029714f64a12c905c000c28000ad4258e4a0ea0138001628000ad425884a0002950 11 2047 4 15 11 2047 25 33554431
def cc_3_151 : Nat → List (Nat × Nat) := unpackCursorV4 0xf21cdb98730d8f77ee85b2b6164ac0cbd9612c241c536fcdc1a1aaa540a09402264407cce190c1e23847000e 0x12ff35c0015a800029725fc4a02b505c000c284964d700036a12fc25c00152800025725f62a0b310109852364c24db00056c13083489831a200029b26064c119d1509800a430c851166024125506c000c304bf41225f4088000a3497b09c4bd894154225800095097c236000b1800016d92f736000053629989a00014c8ab626061b09e4bd44a25e824925406c000c3000031600054800018400015a800029700030a0a6656c0006b400035915daac12f235c0015a800029725e24a12f016c9778b0467050186a25925305c000c280002930001288b2f120976a36000b1800016d8b613609761362cb84c1834258ab012092903600061800626980302400189ae000ad400014b803025097402e00061400056a0000a5c000c28000ad400014a0001850975236000b1825d26d8000b689739b20002d800014d92e626097289c4b904d24a20d8001860000522000a8d25c48d8002c600005b64b84d800054d8c682680015324b80981d42290b2d13060c0962a244824a00d8001860 11 2047 4 15 11 2047 25 33554431
def cc_3_152 : Nat → List (Nat × Nat) := unpackCursorV4 0xc405d16e03700b805c02e01604b005802c01600b005412a01500a80540270c9a83e3991898c4c01838c006001860c0060000c000 0x263e6b931e35000052e47d41723c20a0c4125c98d9a44c68d0263207931803098a1a44c4cd026242784af13023782e4c4015261e09930e04420d8164c3409266a69f33434b9989a3ccb0d0e60649f32b24b56d923ad8490e65447f32923b99291bcc808ce56a29f2a714b98e8a3c69c50de5227eeb113b6b109bb4344ce63825ebee12b98b893ab9448d41a09e99a04b48a823a2d810cfc807e7aa03b36e81b98c00ce62c05f31502b988813cc3008c7a803e28f01b09100b81e804e60e490002a400181182cd04c000124125902c000c104c1cd21cac68930214861a0a24bfc1225f8088e5635c0015a8000297260a4a125805c000c284c1d1600058a0000a4c9821202ccc4824ae0980018409829a44c10d12602290c3314497f0244bec1126046b8002b5000052e4c049424ac0b8001850 13 8191 6 63 11 2047 25 33554431
def cc_3_153 : Nat → List (Nat × Nat) := unpackCursorV4 0xc616206f08f617a03911c80d4427113009804c02601108880440220110058c2811400a0050028014006103001800c0060000c000 0xc33144000490309453267a6a0c3315c6120a647f81425448bd2a745d9a71af4d34d766986b93483599a29aacd10d4a6866a334135099f92f4cf89740014b92ae15e95a8aecab853a54429319e1428c10a0ba884e9a9626d33c12e59a89149fc17a5380bb27d05c92082cc8841564000a521d0518fe8280f3407422e02aa7b2400004a04ce813000308133824800152003308c000124130335e97b9ad4bc4d596c26a52e634e9709a54b68d1a596684000a5e55b12d2bb49580014a4002a4e9701254ce4918005484a6623e64891eb1084f57dc272bae135572898a9904b4001252bb712500049095900f4a6c0724f1035242818958c0b4003053337025000c10cccc5726642a133023856611a4cbc4e1a9a26932e03899681a4bd84b26502992d61409938264c9810258e4b93242549620944c8c492644051321024 13 8191 6 63 11 2047 25 33554431
def cc_3_154 : Nat → List (Nat × Nat) := unpackCursorV4 0xa81412804a6941119b7360666cc198330660cc172a2c3c8780f01e03c0780d21a0340554828d31a016028005 0x9af1ae4d009726b80b935a050000e2c00191426b8498002a400004a64d485026b46b8002b5000052e4d4494000c0b80018505332b62ed91b26c06d935f3609ae9ae000ad4267e4d8000a5c9a81284bc05b26b60d935906094102e0006141870278b361300014904d54d726a86a135325c9a902e4d441426ae8d935646099f1b63244da26a06c8000a6c61b89e2cd44c1834258ae312093f03647fc18263c6b934025c94082e480814263c69934b2349a501c4d240d263e6b8002a5c9998ae4d1c17268c0a131f35c00152e4abc5725000b92010507518a43530511a9a2692af14e8cf8a13a8c4ea68426d33d12e59b0910f3807423002a03035c9a012e000a9423ec0b8001850 11 2047 4 15 11 2047 25 33554431
def cc_3_155 : Nat → List (Nat × Nat) := unpackCursorV4 0xc11b040ba1eb0eaa0a78c9a12680980a600941240490022866984fea3b10dc43214b062c009862600980201880020008001a1830e0618006 0x4dfcd700056a0001a5c9971280b9c1700030a137d35c0015a8499c9700524a000295c9968a83a980e270e8d8002c609c31b6000a9b26584c13842389c111a3a94522700270d5d13493183647981826fc07137c03461a0a22ce04815b48d937a36c0015b04db09a00014c933e2605718a430c8511872258b37120945036000618263e6b8002a5c94682e48241416702753721369a59ae4d009726ea0b800185098f1ae4d009725180b92080506131a030cc9726e42b800295094482e00061425468bd2a845d98e9af4cf8d755b26b937825e9bb92ecdd89700054b33742559b9929000a9440054a12b015e95b0aecac053a5462931a01428c18a0acdc4ea6e226cea412a6a70934a2c17a53a0bb28805c000c2cc89015640e0a4001851000c280f3c07423202a000b4f0005a58002d1c001686002a4f001525800a91c005486000a3f00051d80028dc0014672b614f9540a5ccfc51e35028600093f00049d80024e800126e000936000499800a4bc005256002927001491800613c003096001847000c2180020fc00107600083700041980060bc003056001827000c11800607c003036001817000c09800a91263e4793680289b28124d7891263c4793670289b20124d4c91000547936a234000c144d8c0900626b8002b5000152e324c94250e0b92060500189ae000ad426d44b8c9225094302e48141426d06b9367350000d2e323494000c0b80018509b29ae4d90d426c64b8c892500030ae00065426dc8d936d4609b61b63244d800014c8c3f2549b59264da491263a4792f4124942836480c1826cc0513620240015ae00c4d400014b935525094202e00061400626b8002b5000052e4d509425060b8001850 14 16383 6 63 11 2047 25 33554431
def cc_3_156 : Nat → List (Nat × Nat) := unpackCursorV4 0xc103040c103040bc16c0cab16a42a4160e17e154ac4f0d14a45011014304d8d3408c433100b442034686131c4c00c1c30006181800018000 0x139e35c00152e4e749427380b939b0509cba36000b1a27348c8ded36c0015364d0c981d56290d5314467109c35744d25200d920c0600015ae4d0097263e4a11f805c8f1828000a501aaa268d5525c0014ae4d0854251e0b920b05095222f4aa51767306bd39735d6f61ae4dcc9780054ba002a5c9b692c800a9566884a53562519a09284ac857a56e2bb2b214e9520a4c68450a308282eab13a9cb09b30e84b967224529105e94f02eca381724840b322c05590682948781464140a03d001d08d00a80c4d700054b931e2508fb82e478814000569e002b4b0015a3800ad0c00549e002a4b001523800a90c00547e002a3b00151b800a8ce56e29f2a914b9ca0a3c6a450c00527e00293b00149d000a4dc00526c002933001497800a4b8005256002927001491800a48941c09e99b04b48b023a2dc10c00507e00283b00141b800a0cc00505e00282b001413800a08c7aa03e29101b09180b81ec04c005680eaa14800149a4e491b1dc26d8002b600015364cd4981ab8298e3f14075489c49a81b23da0c0002b500005284e411b00058c0cdf36c0015b4359cd900056c0002a6c99a130354451271e27138e13493483647b01800016b938a15000062c4ccc5023d608138a35c99912835404d23d40a0002d6c6702b4359d590005ac138c35c0015a8000a9726624a138b16c9c48b0353c4d24d00b91e90509c291c4e0c8d2702270d551349bf81c4df40d0062698000a4c998120000a501d5027126704c000c204e14d700056a0002a5c9981283a9c4e24cc0b91e80509c19ae000ad400014b8acc25093282e00061427026b8002b5000152e4cbc9424c80b91e7050 14 16383 6 63 11 2047 25 33554431
def cc_3_157 : Nat → List (Nat × Nat) := unpackCursorV4 0x86021418502140850214081120017f05fc07f01f817b0dec07b01e4251a13054c0118646010064000e863a00d0626388061a185060e1800e 0x1ac86b93bc24c9dd9204ee81327720813b60489da0124ed00f276c2993b503c9d981a1e300b276004938734f9e39a5b984d1ddc268730924f97c125cbc891e5da4873c323f9e011dcefc8de77c4672b814f9550a5ce6051e3542873bd13f68709dcee04ddccc266c4312f5f7895aee049d67e246a0f04f4ce025a45c11d1700873b703f9d901dcec40de75e06656502f29b81593e409c90c0463d601f14980d849005c0f802739e3449d611c4ea88d27500713a60349d61ae000ad400014b803025094b82e484c1427546b8002b5000052e00c094252c0b80018509d41ae000ad400034b934a25000302e000614274c6b8002b5000312e00069400052b93491509d6a36000b181ace6c8f2b3549ca1a6000a9b26904c13ab2389d491a4e384d252a0d92110609d381c4e940d00608b0000c506f5926000a9025280980018406f49ae4e74d400014b803025094982e48401400038b00064506f11264e709026ea2993471406ee1ae4e6cd400034b934625000302e0006140005ad8d6646c9cc1b637b8d727346a13a326c9d11304dd097268a4a138b16c9d08364e801825240b920e050 14 16383 6 63 11 2047 25 33554431
def cc_3_158 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd07ba037406d03da01ae0f5c0668ac70d8e031c05896b1016006a832dcf4f189c04b5096802a0652041d1030106000c001800104020004000010000 0x9ee0224f680f27a40283db02c9ee00e00060407b40593da01c000c080f644f27bc2580019209ee82e4f6c1527b20993d80441ee01e03ec0d01c404839323c07d91a00064b07b00783a601c9e8808000657834c2b40cb156000ca9000a53a7aa2946e21460014a1159c4f80012740009369ea09900284b800325400192601b89126781692320ac3ab02e03f0110e9807801e03b3d201c09309a00064a27a224802d0644bb81e003c0b28828bf43f45ba1ea2bd0dd14e8626bf42f35ba169abd0b0d4e84e69f42634ba0f9a3d060d0e82e4bf40e25ea0592eca9895e5404ab04b2538199293cb893dd7e496eb224a6bd923b5a4919a1e486c5323f62211f2fc08ed77446eb502335a01194a9855e8142ad2a0155a028a7800a53a800296e6714a9ff8a3cfe851a7ec2860029429fa89fcfbc4fa7d827600093a9f389b80024da7c2266ae6132825897cf804ba06625aa1005f4ce82da46015d1720a67e704f3d60259b8411cc6608656603f29c01d93ec0dc9100663dd02f1eb8168a540ac26e04e12502503e811cf7c07c74a03b3d701b000c0ccf5805e7a602b3d0013000c08800b1b275a6d0dee3649cb9b04ddc9b269a4c0d5c14c6710a03ab04e1aa826929906c90a830355497254a8bd2aa45d9ca1af4e5cd740056b937825e9bd12ecdd89726dc4b335d2559a71294d5c9466984a12b315e95c0aecacc53a54a2931a21428c28a0cf344f9d58264c3b12e59d0914a6817a53e0bb29805c92182cc8b815642c0a521f05190a0280f4407423602aa67244000c144f2c09019a698002c5e67022d337d1580058a4ee135e9c81ad4e30d5a70e6a4dee3466b39a28002936794492000a45970120cba88f65c44732db235966118b5a0534005292dfc1450014a0bcb44f5ccc272d631356870989b801340030933c9045000c209f980f4f560726de035319018ce284b25ae2713c61349e281c4f100d27840513c1024 15 32767 7 127 11 2047 25 33554431
def cc_3_159 : Nat → List (Nat × Nat) := unpackCursorV4 0x88061c187021c07159c407005bc169198c6620584161018015f0525648051c14118f833e00ec33b00c4a3100c403100b832c089860680006 0xe6034c0005a8000b179baa8b4d674560016294ff8d6a7fa6ace6b34e6701a680029367e4492000a459fe120800a5359bc2920029456798a0b9e44e5a202633fb04d000c249b881140030833f914c00049235a8d500054b93f82546770b24fdc4f19c0258b4624053191e2ac88c27dc290aea14000049a00028d15a44b800094c0004964fd0d6a7e66ac000a5e53312d29949580014a4002a4e9f91254fc4918005484ab623e57511eafc44e55fc26200092d54f89480024955f824256702d000c14cfc00940030433e51340004923128d327dc498000a445ec8b24fb44f156c258b452400004a44f985016862400008289f20104fad1627d48a0a6324c5a09202d088c15d62980009389f18984fa41327d00813e63489f289e4f900f15444780009246249a62ba89327c6488ac81649f109e00024b22dc4bb04725a82292b41409540642bd16e15d0014a743f8534005298cde14a6d50a34434515b4628800294255309f416c4f554027800093a00049b419c4d4001268afc1320cc097411c4b401403af4601a000c0c8006061ee802c0ca01506100a000604473e2c891a13c000c9604a00d27bc0503a6024 14 16383 6 63 11 2047 25 33554431
def cc_3_160 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00f003801bc1de06c0f097783bc05e02f01780bc05e02d876c09c6ce027011c74331e0cf0078036191288804401c18c0830c006 0x29240005203ae4521ce009000284075c12c50788e283a468e6f1580014a8000a4f283827141b13400149850680e28320692a126482093046985528266b9412250a0882e411d17a0828bad7a34da0b1a2d05492589a48316d1569508aad05051a82028b18d14409b026d03c1165424ad048255a068ab50305562ea2a916e12e820896c1211783308bb39835e6f69aeb7b0d700056b2d673559ca1a9000ad440056a133f25e00052e80029714cc4b2000a5598e9292b689455b24a116d15e0190aec5b453a0902930451428280a0b3884e9ae426ca6112e57189147d017835c0ba1ad05c000c2c832c1563c00a4001851000c28004407425a02aeb7248a020a4000a501d6c2914030480014205024d22810688eb525875992434fc9128042b00029506db8a2501c12280c0894043489fc8a2500c111ada2880009246b61aa5008971cd64a8e53164a0089e000a4b1c824b0d3f25475a124000a571cd62913f8140 13 8191 6 63 11 2047 25 33554431
def cc_3_161 : Nat → List (Nat × Nat) := unpackCursorV4 0xd618a6f9df0ba5742d1d0aa0134e594b0906fa9f03596a0b25332514a0941281f6278484888e31c02cc5800b 0x50f89b28024c0d742440014b633805a1ace2c80029600014a64ff4511d7a490e751480014a039d0520005280ebc148739824000a10287869143b34475d92c3acc922874488e721580014a84e485128720914380445a791800024e15f426000092857c8902d34480001050af8020a1b22c50d51516824b14342545a61184bb0550001270af7130a1982c50c81518a44993e2238a1811a4fd0530001288a6613c00049c00024d156c26142e26c9f693031448f14ca2d80009680004b22ad85827e62780009345a592031348f156446000094857b0a04c284d000124942b248a1512200025328522914281440004a03ae8961694480c4c23c54511839c45600052a000094857a8a04fc84f00052700029345438982bd0480001248000a440004a62d2448169024000082857981050949728484a0b47230a118ae00025600012a942215000049c2bc84c28420b9420050 11 2047 4 15 11 2047 25 33554431
def cc_3_162 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0558028855081a00340027c0cf809f013e02741498a8d0d1806241c28485010a01a4e34806508ca0194031826300c2098402c090f9212182400009 0x28be29000094400062e51951600018a9464450a3192c00029528c2299460140a2f02651741028aa048002c540005a4000ad228aa688002c58a2da2a51689b28b24c945825c00152c515c9500054a1456028a2a01204f51b00038b81121544f68a251441603a00a944b044a288ae000654039e0a8001c5c9560a2074013289408000a45e000e2d00071580208a544e34d0015a49ba0d14005682000a4d2b5124800291689a48340f15a9560ab06d05340032920cb145000ca0a81c1791780a41d004e0670269ec00e8dcc06c56902e2460110a5c06827802d44b04ca2401a51180b1008028001848a24022000612288c088001958a250aa09dc1b019c0b944904ca2382251140f28880688190248b7a2fcf8117a2d48bb4ad35fa561add2acd5e94a6a74a334f6fd1a6d284d2c0056934a0347a4c9a2d238d0c00568348825fa4392dd21895e9084a747e24f000526d1e892e8e4493471247000522d1b490d8de48346a23fa3311dd1708de8a646741715ba070ad502c5665682af2ab1568b78a9c5a854656828f2ab146a050a2bcc44fdd80276d7f137689099b1504bd7e4256bbe1275a8891a84417d33e0b691c05745d829d14813c39c09b45004b000c24d13c11e89808b443043000c209fa40fcf5c0766e503731a81995a00bca740564ff0272450118f7807c52c03613b017040009b5e8971c824a0ebe2489c30aa39d8520005280d752549fb92451009100052b93fe1540014a63380521baa288002940 15 32767 7 127 11 2047 25 33554431
def cc_3_163 : Nat → List (Nat × Nat) := unpackCursorV4 0x9699609608e48648608608607e47c17a178141c3a33a03813612a62a02a02242011e11e00e80c10a1062060003000000 0x5e22362991172906691482344a3d92c0002952902289480048a3f82251f4d128e0489478144a3e02251ecd718e66a0000a549568aa51e4d118ee489478144a3b82200028d0001280000920a3b1af51d4d4a8d069546334655792f00029680014acafc252001527519c92a8e848c002a4253211f31cc8f682a2b52ad15662b89eaefc4d54cc25a0009295e18928002484ad607a5000352b501680060a68e604a001821584a3600029328de48147025c0004a431ccd628de6a8c5626c00052e30685528dc24946c35c0005ac51acd500016a0000a5c00151a000b1628d28a94683580005aa000a9728ce4b0002a5463312800024c000146946214ca2f8260002d128c4290000944 12 4095 5 31 11 2047 25 33554431
def cc_3_164 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40b40ac4ac0ac075c7406c46c06826806806236206205e24c94c04824804804422cc2632031e10e80e00a2043040002 0x1b406b949e238a4989a52740d00058bacde45900162ab385145c006bcd6835da4f9a75270d080014bb46725900052ad26c9468d247345b2316f18ae800a565ace2aa002951a0b0a54ac4519e6e27ad80135a4d02e8006164dd00aa0018513f581e9b9c0d69306b9496238a4989a52400d00056914963440015a4524cd10001490002b48a481a2000b16292e8a8f3636c6b41ae52548e2928469492134a4881c523c0d28f2470000a34a3b8a400025114c88b8000c58557a2a000314291a69148c344a3b12c0002952916291481144a4502452241100016b8c783508e212a47191b0001498c762405588a251d4d600016a8000a5c57e12c00029514c84a1485128a3709251f48e0001468000b48a3c0a400025128f8290000944 12 4095 5 31 11 2047 25 33554431
def cc_3_165 : Nat → List (Nat × Nat) := unpackCursorV4 0xd001a0032836500ca0194031036200bf0b7e02ec25c03b801681209917d32e024c208c190031e043c007800f001c0420303c0848608020a0c0420001 0x49a1ae0002d400014b94bf250a5f02e52f4140005298001944a5d89e00024d29740314b90140014a6000651296e278000934762024000213069c0894b503c00041a05f89200014814b20107618a452c84900030900028400015a7800ad2c005694002b47a611a3000ad0c00149e002a4b000523800a90c00147e000a3d00151d800a8e800146e002a3600051a800a8ce98229f4c014ba5e0a3d2e050c00127e00193b000c9c800a4dc00526600293100149780024ac00124e002923a2a027d06412e57408f1ac04300141f800a0edd84072002837001419800a0c400505e00082b000413800a08e96c03f4b401ba5980bd2c404c0058be002c5b00162d000b15e9c68ac002c530005af800ad6c0016ae002b530005a78002d34005696002b4a0005a3800ad1800168a002a5fa6e92f000a96c0054b4002a57a6c12b000a94c0054a4000a4f000527000293400547e002a3e00151ed14c57e8302b72b91578d58a9800a53c005296ec11490014a3800a50c00528200293f00049d80024dc00526600292f001496800a4ae9a6252002927a66892800a48c005242a1205f000c2da4c415c0030a600284f000c25800612400508e001843000c2080060fc001076000837000c19800a0bc00505a00182b00141500060a69980500028270014135310096960048001823000c108f7c07c0030361d8017000c09b9005100058b8cde45800162a35a11400056b149f354a570a45290511b668b8002c508ec9aa476d1b1b44698002b400015a45278d1000569149d34400162c5271151ad06b8002b586709aa000ad429544714a9234a5409c52484d294e0714a60340005a436051b00058b94a23587001aa3570552948289498344a5122e000b141bfe6a8002c6c7001a6525cd02562288000b5c 15 32767 7 127 11 2047 25 33554431
def cc_3_166 : Nat → List (Nat × Nat) := unpackCursorV4 0xf90369fda03680d517540bb6ae81ba02d84b60271a9b066c09b025469501d9f4ea12c34a052804a011064010f820dc430104200820008000 0x2c5e00162e800ad680056b34e23560015a8800ad34005694000b490005a45388d1800568a000b4100152c800a94400149a002a49000522800a9068b42bb2c6155a2c0a6d3845269be28b1b114176409c800a4c542c09a001849a6f02280061040052a819314400049a00060629b6028002c5e00162e800ad740016b2002b550005a8800ad24005682000a5d00152c80029540054a2002a49001520800a8e800546d4dc15da0e0accb205569b42a345914d9628a2d3641740030b2935055000c28800a5200626b8000a5ca6b02e0006140005694002b46a0f12d4b0c95800549c002a4200151f000a8ca9ae2bd41c15aa6a8ab46c454800129c00294a0014a3000250800527c00093a00049b000a4c800525c00292d1f100e80060669a802a0018115d2928064c9114f0478000a3400149200060a29a0048002c5aa6922b516097a9a24b52c8256a679290002938005494ec72490015230002908005482000a4000151f00028e800146c002a32a0e8ad4b0855800529cec71490014a1000a50400527c002932001497000a4b699c05a0018290ed812800608400569e002b4b0015a3800ad0c00149e001a4b000523800690c00147e001a3b00051b80068ce8ac29f41a14b95f0a3c6b850c00527e00293b00149b800a4cc00325e00092b000493800648c00309e00184b000c23800610c00307e00183b000c1b80020cc00305e00082b000413800608c00303e00181b000c0b800604c0034a0001858000c28000a09000348845023c00051a53244a2990248002824000d2205908f00014680028240ed012000a0500058b54cb4560005a6800ad2800368c000b4550b12f532896926a4ad4c72520005270006928003492001a460005210006904001480001a3e00051d00028d8003464ec51490014a0d3184b47c42521db125a62890a84c1780030b4932056000c29000a138003094001849000c24000a118003084001841000c2000060f8001074000836000c19000a0b800305a3e001e000c0d07640580030240008340015a7000ad3400149a000a45000ca48006505ce00934c30410005a42850d10003290002940 14 16383 6 63 11 2047 25 33554431
def cc_3_167 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc00b906b802b702b700b5049f2c9e819e809c058828880088008800880085068500850082066b2e6b006904532c3c2e0fd90f800e0303950301028102800005 0x151e53fc8d25b2250000924000c1453f80915e82b0000954a31094000249000128c00094557a09d53e84daa0069f4fd34ba7e1a3d3ecd0c00549e002a4b001523800a90c00547e002a3b00151b800a8cc00129e00094ba7c8a5000251c00128c00094300049f80024ed6ac27400093700049b00024cc00125e00092b000493800248c00309e00184b000c23800610c00307e00183b000c1b80060cc00305e00182b000c13800608c00103e00081b00040b800204c001290002b5001812800025429ec0b80018500005a48002d068c04bd42425a96a92b46e894800549c002a4a001523000a90800147c000a3a00051b00028ca9ee2bd42215aa7a8ab46dc54800529c00294a0014a3000a50800127c00093a00049b00024c800125c00092d000c26800611400307a000835000c1680060a400304a001821000c0e800606400302a001811a789ae000ad400014b92d6250a7802e00061400052994ee14487389e00024d00030314ed0140015a7800ad2c00568e002b43000527800292c00148e000a4300051f80028ec001472000a3700051980028c69e629f4f214ba778a3d3b050c00527e00293b00149b800a4cc00125e00092b000493800248c00309e00184b000c23800610c00307e00183d000c1d80060dc00306a00183300041780060b4001056000827000412800208c00303e00181b000c0b800604c00128c000945a7500cabcc04400369e001b4b000da38006d0c00549e002a4b001523800a90c00347e001a3b000d1b80068cc00129e00094ba748a5000251c00128c00094300049f80024ec00126e00093300049780024ac00124e000923a2f027d08412e5a408f1b6043000c1f80060ec00306e001833001417800a0ac00504e00282300040f800206c001032000817000409ad5004400569e002b4b0015a3800ad0c00149e000a4b000523800290c00147e000a3b00051c80028dc001466000a31a2e8a7d08052e59c28f1b414300149f800a4ec00526e00293300049780024ac00124e000923000c27800612c00308e001843000c1f80060f4003076001837000c1a80060cc00105e00182d000415800209c00104a000823000c0f800606c00302e00181300062f80031780018b751045a00062b80031580018a750c4520015af800ad6c0056ae002b530005a78002d3800569a000a5f00052dd4209680014ae000a56000529800293c00149c000a4d00051f80028f8001476000a39000519800a8c800146345c15fa0f8adcb3455e3662a600094f0004a7540c5369f029800094b0004a4800251c00128a0009430004a153d05069d628000293f00149d800a4dc00526600092f00049580024a400124e0009235a9890800617c0030b6001857000c29800213c00109c00184da74026000212c001092000847000422800210c001084001841a7382000060fc00307a00183b000c1b80060d400306600082f000c1680020ac00104e000825000411800607c003036001817000c09800251174a2694c303400162f000b1740016ba000b55a7292f000a9769c449c002a4200151f000a8f5cde2b34e4151001496d3484940030b2001851001416800a0a800504d4cb025a610120002d700052b803134c0005262d6c9029c0098001840 16 65535 7 127 11 2047 25 33554431
def cc_3_168 : Nat → List (Nat × Nat) := unpackCursorV4 0x86108581850184818401840084008204820077164cd54c804a844a803c9c3c803c803a052b9d2b012b0029831c9a1c80198619011802032a0300030000060000 0x152b000a95400548d52424500151f54888f58d025b521129a90092aa1c484b1807a0028352b901680060a6a3e04a00182100052e000a8d0001498000a345da1242d6c8c2a3005800182000162d547515aa386b4002b5600152f000a97400548d51b24500151f54688f5d9429200294100149cad684c58cc25b519129a8b892aa0c484ae005a001829a8b01280060840058be002c5b00162d000b15ea548ac002c530005af800ad6ea4a6b4000b570015ab000ad4c00169e002b4e0005a68002d1c00168a002b430015a1000a97c0054bc002a5ba8f12d000a95c0054ac002a53a8a929000291c00148c000a4500151f800a8f800547b46615fa130adcb7c55e3782a600294f0014a5bb2452400528e0029430014a0800a4fc00127600293900049b800a4cd6b226200292f631896800a4ac005252002927001492800a48d500242a1805f000c2da4ec15c0030a600284f000c25800612400508e001843000c2080060fcb1607a00083b00041b800a0d400306600282f2b601680060ac003052002827001412800608c0030423e301f000c0d877405c00302600294c0c909e0006062a26028002c5d00162a8002d580016aa002b4e0015a5000ad18005684000a5d00052a8002924001482000a3d00051c80028d40014632dd13da8909cd4444d684426200184d000c2280060f4003072001835000c1880060b400104abb43480015a000c08c2a1c07800183000162e800b1540016bc000b5d0015a7000ad2800568c002b4200052ed42c9680014ac000a5500051ed42c8e8001472000a3600051a80028d000146346413da8789cd4344d636e2620009295ac09080060f4003072001835000c1880028d1e2c29800293ca75026000317aa168a4000b4e0015a680029580014aa000a4ea85126800a8f800546400094ea820a6d3e453000128a000942a84894abc848400109c00184da74826000211400108400183d000c1a80060b400304a002b485349a20648920001288001848a838220002571e2c488af4120a8322f4b7516aa0a8ad4644520015a6800ad2400568a002b41a8212d000295800149ab5724a000524800291800148a000a44000520d18457a84a2b52d81568dd8a9000251800128a00293e00149d000a4d800526400092e00049500024a400124c0009225ab890ad5848000309a001849000c22800610400303a001819000c0a800604400549150224485a8a40002510003091501044 16 65535 7 127 11 2047 25 33554431
def cc_3_169 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc81ad9e884b8800880085067a167a0079026b1c6a81698259a0598059805607491a23cb23802301139f1282128012801182021f010201000002000000000000 0x28802954135a000dab00029780034b4001a56000529000a93aa804946fb24600152100068f8001474000a36000d1900064e56be26353f12d1f30948788496a7c242a1d05e000c290006128df208c00183e000c1915f00b800305a00181a0ef80b55f117c0058b757b4570016298002d7c0016bb56e35bab49ad0002d5eaee6ac000b550005a7800ad2c00168e002b4300052f80029780014ba002a4f00152755d492ea2a495574247ab7923000a90c00548556e23fab611f55a48f69082bf42c15b9758abc70454c00529eecc14b6c70a3800a50d97e27e00093b5f989c80024dd6d4266b5e131ab4097b1bc4b6acc257563129ab0093d52c496a88246a8d12151202f800616d27c0ae001853001427800612cdf008e001843000c1f80020ec00106e001833aa181795ec0b4003056001829aa1013d4f40940030460018211f200f800606c3bc02e0018130189a6000ad00001498030240a9d02600061000018bc000c5d0015ac800ad4400569a002b490015a2800ad040014ba000a55000526800292400148a000a41a360a6d4ec526a7228b1bf141000c26800612400308a0018410c98a206484f00018bc000c5d0015ae800ad640056aa002b510015a4800ad040014ba000a5900052a800294400149a000a4500151d00028e400146c000a31a9b8aed0a45665ce2ab536151000c2e80061640030aa001851000c1e80060d400129003135c018128000ad28001692000b460005a0d0ac96a5ca4ac002a4e00152100028e800146d53415ea148ad54cc55a37e2a400294e0014a5000a51800528400093e00049d00024d800126400092e000496800613400308a001829000c108006074003032001815000c08800ad3032668819223800051a00024d0003071530034a361af54c4d6a5ce6ad52f3520015a7000ad2800568c002b4200051e80028e400146a000a31a150ad4b9055800529c00294200049f00024f4001254000926000c1e80060e400306a001831000c0c80060440058be002c5b00162b800b14c0016bf53835e0005ad8002d680016af5353560005a98002d4800169e002b4e0005a6800297c0014b6000a57000529800292c005494000a490005238002918001486000a4100051b80028d800146b46a15fa138adcb8c55e37a2a600294f0014a5800a51c00528600093f00049e80024eea64272000937a9709a80024cc00126200092f000495800249c00124600185f000c2d800615c0030a600184f000c26800612c00308e001845000c2180020fc00107a00083b000c1c80020dc00306a00083300041880020bc001056000827000411800607c003036001817000c09ad749000058bc002c5d0015af0002d740016ab52c352a949a5000ad180054bc000a5d00052e0002956a3a4a4002a4e001526800a916a3a484002a3e00151eb9c4566a562a20029395ae098b1b44b400524a001859000c2896340f400506a57a02d0014128002d70005468002a40000c24000b16aa528ac002b5e0015ae800ad56a386a4000b460005a280029580014aa002a4e001526d4a091400548551c23d00151d000a8d800546a002a347658a4800a5058d827a002935a93894abd44840030920018412bc81e800a0d4b1405b526025000526548c8f2a46688000a34 16 65535 7 127 11 2047 25 33554431
def cc_3_170 : Nat → List (Nat × Nat) := unpackCursorV4 0xc826403009800b62db02d815c4a6253029813859c04e027012849404a023087693a01910c805c22e015086121860420200100002 0xaaca48000638aaf938aa882c562250aac238aae950aa802c5fbb4898db4000163caaa83caa7030aacb4aaac3465fb9395b293198d3405da23caaa03caa6830aaaa48aaa2405fb23898ca30000d2caa8a4aaa82465fb0295b1821aa7248aa6a4098c2300f182caaf35aaae35600065e0cc25a017a5600065200164eaada4aaad249aaba486c9246001642aab24100164053323e00063a5faa3900063656d23298ba3156ca30a3715e8e115276794a6c794663d13e5fa9395b59325b113163892e53212daa982eaa902daa782c000c290f1025aa6022000c21000c201f381d0f0015aa414485c93caa512caa301454f128aa4124549928aa312454e238aa4a3458516c00155caa395487514c53213c000c18aa28142c134c000e6c51124c000e3c000c382be034aa0a4c000e3c2be02c000c200006345b0130 13 8191 6 63 10 1023 24 16777215
def cc_3_171 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc4b5b3e9445103a2014402801488f9003141a182428183050406080321e6008be0514d22804304683cb831681270c4e009c0069a0c0216040058000 0xb5eabc1a9000ad2800168d3ed25a97792b000a938005484cc223d00051d00028d800146a03215e55b0ad2bb45583222a400294e0014a5000a51800528400093e66109e80024e800126c00093500049a00024c800125c00092d000c1e80020d4003052001821000c0e800606400302a00181100062f800317aad88ba000b5f0015ae8002d6c0016b2000b570005aa8002d4c0056a2002b4f0015a5800ad1c005686000a5f00052f000297400149e000a4e000525800292400148757724200052080028fc001476002a3a00051b80028d800146600095fabf8ae800256c0012b20009570004aa800254eafc2a348614fa168a5cbb851e38628600293f00149d800a4dc00526600092f66089680024ac00124e000925000491800217c0030ba00085b00042c800215c0010aa000853000c28800613c003096001847000c2180060fc003076001837000c1980020bc00305a00082b000413800209400104600181f000c0d800605c0030275763580005aa00029700054b0000a54001528000a932ae6488002a6ca8e924000a902aba468ac413400062f55b51740014bd57a25dabc92e000293800149a002a3a00151b0002566af02a2c7612daae09280060b400304a000a340015ae546cd52a38698002a6cabb126000a8f00054b951b24800152055ac8f0001690000a445b489029d45100018bc002c5a00162b000314aae66bc002b52a8d9a7000ad36ad64b4002a56000526800a92400148a002a4100151c800a8c6ae429aece1496c90a2d5c450400527ad91135001494ada0486ae009a00184937d822800610400507a6fa03500063600031900016c8000a6c00051a0002d780016ba000b55ab69a9000ad2800168c000a5600052a800a938005494002a4600152100028faada47aa6a13d00049aa9984b55d2252bc312555b09080060f400106a00182d000c14800609400304355f23400049a0002d580016aa000a5e00052ed47092aad648c000a3600051a80028d2ad4272af613163c096d578494b0405b54102563c1a632cc9b28ea498afc23cab389c31c44d2a94248b67240ab391e2a708c0001290af61405db89a521497a0b24a4ed024a6c812333008f956e46400095e0cc0ad00bc5580012a400294e7670a55594518005284aeb13e00049d00024d956c264afc12e54e0968fa00b43c204a3e601d000c0cd59005400302355934caa889e5588d600056a0000b485b09a0557893153e478b661406388965524482ac2078001830 15 32767 7 127 11 2047 25 33554431
def cc_3_172 : Nat → List (Nat × Nat) := unpackCursorV4 0x90809080829c779677807780730972026e876e806e806e806c846c806c805c215906590059004e164e004d814a86480545064500450042854280349c0d4f001a 0x2c5e00062d00031580058a4002b5aad09ab5490d3800569a000a4d0015248002914005482002a39001518d67c535da6292d96145acf0a0bb544e400526359d04d000c249c0811400308200283d38081a96440b400504a000b5dab69ad0002d580016aa000a5e00052e800a938005494002a4600152100028faada47a0009395b7098a9904b553e252bb712557e09080060b4003052001825000c10b2009900054b959a25497b9262ad88f2b2e270c90134000c1456640925ec47958a124ab51a6331c932b2e478ae82306640a60002511786269595344aca1222f5c512b2608959235eab51a9549cd2aa1268d3e225a97a92b33288f998c47abc723557e91900c85780012b40009560c88a9000a539da62955911460014a12a984fa13627aaa013c00049d00024d978e26aafc13255b0972ba04b4b2007a5060351f600e8006066b2002a00181163c1a60002d115d2478cc514c64809656244800644bc000a5a00052b064494800549d58d24a6cb123000a9094c847c000a3a00051b2c248ca8602b52f415664d09f2db44c992025ca6612dac601680060a43ce04a001821ac50962bd8d315d04715892345698b24fd05314cc278001a644a092600068f00030705840342c11a60002d1000347858f04c2c201600060800054995842440e911e00028d02ac04952634a000da300069780014b4000a56000d29000a93ab0a49470224600152100068f8001474000a36000d19560c4b47d82521e7125ac109080061692800ac00184a38002300060f800306458402e000c168fa80780030255ad45f00162dd6b115c0058a6000b5fad29af0002d740016ae000b55ab71a9d5a4d4800169e002b4ba929a50002d1ea1068c002b4300052b80029580014aa002a4f001527568c92ea3c4955a2247ace123000a90c00548556e23facd91f55a48f690e2bf42f15b9798abc71454c00529eed114b6ca8a3800a50d99227ecc413d00049d80024dd78c26ab6c133acc097b2144b6b2c25758f129ac7093d62c496b10246ae612151282f800616d27e0ae001853001427800612cdfe08e001843000c1f96380f400107600083728281a80060ceb0e05e58302d000c1580060a6b0c04f581025000c1180060847d203e00181b0f300b800604d4cc8ba191459532a2a80c91440056ba002b590015aa800ad440014ba000a5900052a80029440012ac000955a170a54bc051800527c00293200049500024980030ba001859000c2a8006144003032001811 16 65535 7 127 11 2047 25 33554431
def cc_3_173 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c014e0024458f6d77154332b17744bb805dc02e4154a508fab47809e4b0ca504f2c11eb8880c3b121b840dc00680c340018040b02028601204068501c300a0805000005 0x302690002b400015a7800ad2c005694002b47ae19a3000ad0eb8449e9a124b3281239c8490c00547e002a3b00151b800a8cc00529e00294b0014a3800a50c00527e00293b00149b800a4cc00525e00292b001493800a48e94c09f43804b9be023c74010c00507e00283b76b81c800a0dc005066002831ae0017d6fc0aeb7c04f5bd02300140f800a06c00502e00281300162f800b1740058b6002c5a00162bd7a91580058aa002b5faf41af000ad7400569e002b4e0015a6800a97c0054b6002a57001529800a93c005496002a47001521800a8fc00147a002a3b00151d000a8e6bca470002a3700151b00028d6bc8468002a33001518d29457e86e2b737b1578e78a9800a53c005296ed61490014a3800a50c00528200293f00149e800a4ec0052755e2139aec09c000a4dc00526d5d4135ae589a000a4cc00526200292f001495800a49c005246a3d05f4d002da52c15d17a0a600284f001425800a11c00508600283f00141e800a0ec005074001839ae501c000a0dc00506d5c5035ade01a000a0cc00306200282f001415800a09c0050463ee01f14c00d87a405c104026002b4f0015a5800ad1c005686000a4f000525800291c001486000a3f00051d80028dc00146748d14fa1b0a5cc2051e39a28600293f00149d800a4dc00526600092f000495800249c00124600184f000c25800611c00308600183f000c1d80060dc00306600082f000415800209c00104600181f000c0d800605c003026002b4f0015a5800ad1c005686000a4f000525800291c001486000a3f00051dd6ac8e800146e000a36000519800a53c0052960029470014a1d2304fe86a2773061378e609980024bc001256000929000493800248d6ea24200184f000c25800611c00308600183f000c1d80060dc00306600082f000415800209c00104600181f000c0d800605c00302748b25e5a092d4c0095a10e4a4002a4e001525000a918005484000a3e00051d00028d8001464aaf15e0cc0ad00bc5595f82a400294e0014a5000a51800528400093e00049d00024d800126400092e00049680060b4003052001825000c108006074003032001815000c08800a532b6e28908813c000c0c56d805000569e002b4b0015a3800ad0c00149e000a4b000523800290c00147e000a3b00051b80028cd60629eb4114b9800a3d6d450c00527e00293b00149b800a4cc00125e00092b000493800248c00309e00184b000c23800610c00307e00183b000c1b80060cc00105e00082b000413800208c00303e00181b000c0b800604d4c88bc19845a017a2b29a114800569a002b490015a2800ad06b524b4000a560005270002934001498000a49000522add090800148348115ea1a0ad30c855a3962a400094e0004a6800a4f800527400293600149900024b80012540009290004940002498001244b741215b98900006134003092001845000c208006074003032001815000c08d1e04b2b6469f43434b6191a3b2acd0c00549e002a4b001523800a90c00547e002a3b00151b800a8cc00129e00094bad38a5000251c00128c00094300049f80024f8001276000937000499adcc4c800125e00092b000493800248c00309e00184b000c23800610c00307e00183b000c1b80060cc00305e00182b000c13800608c00103e00081b00040b800204c00569e002b4b0015a3800ad0c00149e000a4b000523800290c00147e000a3b00051b80028ce91429f43314b97e8a3c72450c00527e00293b00149b800a4cc00125e00092b000493800248c00309e00184b000c23800610c00307e00183b000c1b80060cc00105e00082b000413800208c00303e00181b000c0b800604c00369e001b4b000da38006d0c00549e002a4b001523800a90c00347e001a3b000d1b80068cc00129e00094bad30a5000251c00128c00094300049f80024ec00126e00093300049780024ac00124e000923a44827d0c812e5f408f1c8043000c1f80060ec00306e001833001417800a0ac00504e00282300040f800206c001032000817000409adc00440018bf59b45e00062e800ad7c0056b6002b570015a98002d3c00169a000b4b0005a5000ad26b74690000b470005a3000ad16b72688000b430005a0800296eb4a4b4000a5900052b80029580014a6000a51000523800291800148a000a3f00051d80028dc00146748815fa188adcbe455e38e2a600094f0004a6800252c0012955b8149ada0a4000251c00128d5b3145ad88a2000250c00128200293f00149d800a4dc00526600092f00049580024a400124e0009235b7890800617c0030b6001857000c29800213c00109a00084b0004250006126b600900008470004230006116b5e08800084300042080060fc003076001837000c1980020bc001056000827000411800607c003036001817000c098002d72a386a0002a540005b65690d82a52690000a6c00153400029900054c0002a4cad092200028d800146b59512957d090af5c932b28250af91200004a30002516b5027caf91320004a30002516b26032af8011ab6a2f000317400169a000b4a0005a3000ad16b56688000a5600052a800291ab5448b5792440004a6800252800128d5a9145ad38a256484a55ee24200084d000425000211800308b5a6044a919a200028d00056b9524354001532569093000547951c3580005aa54a0d200054b95242480015200002d42a464a0a673445ad92400029100030915a0044 17 131071 7 127 11 2047 25 33554431
def cc_3_174 : Nat → List (Nat × Nat) := unpackCursorV4 0xee17b80ee03a84ea03a80c2a3080bf0ef8193ae4c08f123818e023808a12202880172c34a0d003400c042f04266090014404041000010000 0x43e4512bc2278002934af000c577c050005098249044aee01e000a0d000569e002b4b0015a3800ad0c00549e002a4b001523800a90c00547e002a3b00151b800a8cdcfc29eeb314b9c00a3d77850c00527e00293b00149b800a4cc00525e00292b001493800a48d47e09e9a304b4a6823a30410c00507e00283b00141b800a0cc00505e00282b001413800a08ebba03f5db01baed00bd76404d9d66a0e74158aeb8a8000a4d00058b55d64566b41af0660d6805e6acdf83520015a7000ad29db6692002b460015a1000ad04005680000a3d00151c80028d400546349215ea1d0ad357455a3a82a400294e0014a53b6c525db42900029460014a1000a50400528000293e00149e800a4b800525400292600149157540f40030721ed035000c188fc80745360321eb015042808800ad3800569ae74249ae9920d24cd10005098258044ae7816000a090304690002b400015a7800ad2c005694002b47ae91a3000ad0eba249f43a24b6ae923b71890c00547e002a3b76d11c800a8dc005466002a310014a7800a52c00528e00294300149f800a4ec00526e002933001497800a4ac00524e00292351f027a68812d29808e8bf04300141f800a0ec00506e002833ae8017d7380aeb9a04f5cc02300140f800a06c00502e0028130015a7800ad2c00568e002b43000d27800692c00348e001a43000d1f80068ec00346e001a33a538a7d0e452e6fc28f1d214300149f800a4ec00526e002933000c9780064ac00324e001923000c27800612c00308e001843000c1f80060ec00306e001833000c1780060ac00304e001823000c0f800606c00302e001813000da257208e000146800283400140a000b16ab928ac65635e000dad0006d58ecc6a4002b4e000da50006d18005684000a3d00151c80028d4005462ed81490014a0d71c4f47e22721ed135ae3098a89c1793420b465005645f029000a138005094002846001421000a0f800507a00282e001415000a0980050443ef01e14d00d07a8058108024002b4e0015a6b9cc126b88082a28344001526091c912b82250002924 14 16383 6 63 11 2047 25 33554431
def cc_3_175 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d009d009a858d9a8d018a858982898088828409840084008400828382807e88574f570057005504491848813d963d803b8425ac11a811010022000000000000 0x3a66b8001b5000052e57f49402de0b8002c5d000e2c800b1540038a265635d000dac9dbcd540036a2000a5daff92c8002954b284a21f215daff0acd7f05547ee2a274605632a82aa6981292a208c7b203a38881b164c0b891e0443f601e04500957c8152bf42d800196032a8321e481512fc08874805cafa0281d1c172be60a0001d6c389a362548db00054d95f8260afb8b657d8580e8c0b95f1050afa12857cc542be40b8001968af88b21c14510e8a0d800284c38782257c00f0005068002c5f00162f000b176c4a6bf61f35eaf41aed894d3ec3e69c002b4b0015a4800ad0ebd4684002b4100152f8002976c3c4b751e25900152b8002956c3a4a7616251001527d6b092c00548f57b24300151f800a8eea54472002a37001519d38c8c6c2a2bf61215db080adb99c566c182aedd8155b038a9d80454695629f43d14b9c40a3c76050c00527ef4113d76e89db6944ddb3026a002933665897800a4ac00524eb76123b0002fd7ec176bf20b6001859afa82b9d10156bde0a6001851520827a69412d2a008e8c404300141f9fd00f4f6207671003738201a800a0ccb2405e00282b001413923408c7ea03e29e01b0f800b822004ebce6915d72446758a257101100058bc002c5daf69af000ad76bd86b95e934e0015a6800a8e80054735e623800151b000a8c5ce42b35eb15100149e800a4e800526d5d6135ae909a000a0f4005074002836ae481ad70c0d00016b8002c5e00162e800ad680056b35e93560015a8d7a4d1800568a000a4d0015248002914005482d6814d6798a4b7f05159bc282ce41390014989958134003092769045000c20800ad3800569ae75149af38a0800ad3c005696002b4a0015a3d798d18005686002a4f001525800a91c005486002a3f00151d800a8dc0054674aa14fa1e0a5ce1051e3ae28600293f00149dbb704e400526e002933001498800a4bc005256002927001491a90013d34809694e047461821800a0fc005076002837001419800a0bc0050560028270014118fd007c53a0361ef017043809800ad3c005696002b470015a1800293c001496000a4700052180028fc001476000a37000519d2a453e8762973821478ea8a1800a4fc00527600293700149980024bc001256000927000491800613c003096001847000c2180060fc003076001837000c1980020bc001056000827000411800607c003036001817000c09800a4829504bceb325a9c012b43e094800549c002a4a001523000a90800547c002a3a00151b000a8c99c22bc19815a0178ab337854800529c00294a0014a3000a50800527c00093a00049b000a4c800525c00292d1f98168a700a43d804a0860211f880e8006066bc602a001811 16 65535 7 127 11 2047 25 33554431
def cc_3_176 : Nat → List (Nat × Nat) := unpackCursorV4 0x99164c693024c08e163808e022847069a866a01a414f69381481918246011023b24ec03b00ec03710c073000bc12d08b402c041e50118001 0x56d9522360000532000a952b424895223680015b254b0d200014d951d2480015202ed0920001480a7b230b0d8160006080001480454230b0c8965860482b486b4002b560015a5000ad180014bc002a5a00152b000294800149c002a4a001523000290800547d52223d00149cadf04c599c25b61c129b0d092addc4840050724900312ca01680060a6c2e04a001821677ab63688d700056a16111686f20b2366c4d02e02b8002c5d0c8a2c800b1540648a2d6835d0015acb7fcd540056a2000a5db0a12c800295599c4a2de41566b38aad0f852a71628cede13a6d389b33344b96f62441f205d000c2cd84c1540030a22a1019046008d828551cec8d961126c734930359c591cba2a93fd1446f28ae582c541bb42b96091506702b636a51b27186d8002a6cb079303790572c102a160e06cb068304e28d72c164a160a15cb0482858111b1cd24d16082646cd122378c5b0005298da4144b03118581491000528801d120b0222f57ad14aa566934e4341a0092d4e24959e8449ae7824a6d3123366491599847cb7a2320190af000a5680052ac1911520014a73d085359bc294daa1468858a2b68c51000528560313e00049d00024d96ee264ce012e7348969fd4134e0e08a2a00290458108fdc074003033602015000c0880075b0e1c6b8002b50afd0341d18190e0c068001a4c 14 16383 6 63 11 2047 25 33554431
def cc_3_177 : Nat → List (Nat × Nat) := unpackCursorV4 0xa200a102a100a100a0029b89764b760076007600740474006c8f5f9a5f805e825e804e214e004316430040854080339a0c4f0a040a000981098007840780000f 0xc2458f811000309163b044000cac58fc550f340d865605c44782258f40f000506963c02cb1d012000b17c0058bc002c5d0015add8c8d680056b3625357b0f9ab000ad4c0056a3625347b0f9a358c4d140054bf5ad25b00152bd5f094c00549e000a4db36125d9a092400548e000a45b33921d45490400547e002a3b00151b800a8ce95a2bf44115b9c88abc77054eccc29edfa14db320a5d984526cba28f651145b248a1b89450400527eee813b76f89cb6d04dc005266d14131668097800a4ac00524eb7d12352182fa6a416d2ac0ae8c8053b240279da0136c8c096001849b22823d904116c7208600184100141f9ecc0ece3806e0028332ca817800a0ac00504e4910231ff00f8a9006c3ec02e0900137289a658d8902c6027163504c00162f000b176bd26ac002b55b1b9a3000ad16bd8688002a49001520b6cc536c6828b62f1390014989c6c136c6608a002c5e00162ed7a4d780056bb5e934e0015a4800ad08005682000a5d00152c80029540054a2002a39001518b78c5759c02b2d671556778a8800a4f5b5e26a74505d000c2c99541540030a200283d38b81ad8c0911ca228962f45e001629000ad240056833f725a9c792b000a93800549adac24500152100c85799c02b4cdf1560c88a9000a53800529a00294c0014a5000a519b5828a00294200149f00024e800126c002932001497000a4b400509a7150451fe00e8006066c5c02a0018110191af3754d69ace6ac1913520015a7000ad2800568c002b4200051e800a8e400146a002a31a200ad4e3855800529c00294200149f000a4f6c5807a0018390fa01a80060c4005698001b44b1511c00028d0005068001b5e3a09ad1954d580036a4002b4e000da50006d18005684000a3d00151c80028d400546362913d1fe09c87d04d6c502629a805a4aa02b000a13800508400283e00141e800a0a800504c3fa01e047809000b17ec648bc002c5d00162b800b1540058a6002c520015abd8c4d580056aa002b4f0015a7000ad340054be002a5b00152b800a94c00549e002a4b001524800a91c005486002a4100151f80028f4005476002a3900151b80028d4005466002a31a560afd0fc56e71a2af1da1530014a7800a5340052960029476d58a2800a50c00527e00293d00149dd8b44e400526f62b135001499800a4c400525e00292b001493800a48d4840be9a705b4a982ba31814c00509e00284d001425800a11ce2808a00284300141f800a0f400507600183900141bd89c0d4005066001831001417800a0ac00504e0028231fc80f8a8806c3e602e08d0130016b6000b1700056b0002b50b030a0000ad42c46461605150b1101e000b1780058ba002b5e0015ae8002d7000569c002b4db1211cd4748c5cec2b36041516d109ed8844d4e1c07b620035 16 65535 7 127 11 2047 25 33554431
def cc_3_178 : Nat → List (Nat × Nat) := unpackCursorV4 0x930220b8411fc57f01ec47b01ec07615d807211c806e1116945010444100fc23f00fc03d08d092e18b412a0c98425048c2220411e0400004 0x33cd171dc26b8002b50b109a2000a972cc04a0dfd14cb278a03b944e2cbe0b965e0505ad9a64ef0932cb00980018409dd9a6346cd0000149965704cb2982058d8d2ac4668cee413968d8988006d32774498d1a240b2c0a6595c502c6a495622246771814b468086772698001a4cb2992007ec1300058bc19845a017a2b000b14ac686b56213569dc1a737b4d35bd8698002b496b39a2b464d0800568365c24e00052680029319a8492000a45b2d9215968906cb24814a415e8ee8a937f4539ad029aee913a77109cb6d44d9a32262cd112e5c0091595813acaa09b65404c000c2487e8116ca4084001841000c2010040743f002b65014c89b09a59384b2c96028e33148b270a238ac522c96288e32258b2792a3a105b1ad02b9151144b2689e000a4d2c9803164a01438f2360007170e1c6a8a37344b2382c1da8152c8008964715c000ca81da41500038b96203443b502658fc100003498001b4868b09805e00500058bc001c5a000e2b000b14ac666b56203563ac9a68006d24caa68a001b41000526965c92400148b644241b218a690005243f428b64214177009cb4544c54780bc8c90523b50271958134f6807471d0362cb017124c08854c0341f7016b2002622000d2c7c05963b014 14 16383 6 63 11 2047 25 33554431
def cc_3_179 : Nat → List (Nat × Nat) := unpackCursorV4 0xa049e19c19a15fe52646644138638038005a021001 0xb1222a000ad72a346a0000a5454289e0002900001480002c5ab1222b000ad7aaec6a4002b4a0015a3000a9780014b4000a560015290002938005494002a46000521000a8faa3447aee71490014a0b3584f400526acd412db35894d9a84956fe24259803d00141a965c0b4003053669025000c10d475152a346b0002b540015360002972ae6488db846c66f22e3688d5293e6896651586fe8aa5940512cca4b8e3225077312437f0551cec290002940a5712f4560949c8a494db624666911f2e048c80052bc19815a0178ab000a54800529cce014a6db8a3000a50acc627c00093a00049b2dfc4c99bc25ce3212d20101687e409480003a001819b3100a8006046c46689622234 12 4095 5 31 11 2047 25 33554431
def cur_3 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_3_179 (Nat.sub p 5728)) (cc_3_178 (Nat.sub p 5696)) (Nat.blt p 5728)) (cc_3_177 (Nat.sub p 5664)) (Nat.blt p 5696)) (cc_3_176 (Nat.sub p 5632)) (Nat.blt p 5664)) (cc_3_175 (Nat.sub p 5600)) (Nat.blt p 5632)) (cc_3_174 (Nat.sub p 5568)) (Nat.blt p 5600)) (cc_3_173 (Nat.sub p 5536)) (Nat.blt p 5568)) (cc_3_172 (Nat.sub p 5504)) (Nat.blt p 5536)) (cc_3_171 (Nat.sub p 5472)) (Nat.blt p 5504)) (cc_3_170 (Nat.sub p 5440)) (Nat.blt p 5472)) (cc_3_169 (Nat.sub p 5408)) (Nat.blt p 5440)) (cc_3_168 (Nat.sub p 5376)) (Nat.blt p 5408)) (cc_3_167 (Nat.sub p 5344)) (Nat.blt p 5376)) (cc_3_166 (Nat.sub p 5312)) (Nat.blt p 5344)) (cc_3_165 (Nat.sub p 5280)) (Nat.blt p 5312)) (cc_3_164 (Nat.sub p 5248)) (Nat.blt p 5280)) (cc_3_163 (Nat.sub p 5216)) (Nat.blt p 5248)) (cc_3_162 (Nat.sub p 5184)) (Nat.blt p 5216)) (cc_3_161 (Nat.sub p 5152)) (Nat.blt p 5184)) (cc_3_160 (Nat.sub p 5120)) (Nat.blt p 5152)) (cc_3_159 (Nat.sub p 5088)) (Nat.blt p 5120)) (cc_3_158 (Nat.sub p 5056)) (Nat.blt p 5088)) (cc_3_157 (Nat.sub p 5024)) (Nat.blt p 5056)) (cc_3_156 (Nat.sub p 4992)) (Nat.blt p 5024)) (cc_3_155 (Nat.sub p 4960)) (Nat.blt p 4992)) (cc_3_154 (Nat.sub p 4928)) (Nat.blt p 4960)) (cc_3_153 (Nat.sub p 4896)) (Nat.blt p 4928)) (cc_3_152 (Nat.sub p 4864)) (Nat.blt p 4896)) (cc_3_151 (Nat.sub p 4832)) (Nat.blt p 4864)) (cc_3_150 (Nat.sub p 4800)) (Nat.blt p 4832)) (cc_3_149 (Nat.sub p 4768)) (Nat.blt p 4800)) (cc_3_148 (Nat.sub p 4736)) (Nat.blt p 4768)) (cc_3_147 (Nat.sub p 4704)) (Nat.blt p 4736)) (cc_3_146 (Nat.sub p 4672)) (Nat.blt p 4704)) (cc_3_145 (Nat.sub p 4640)) (Nat.blt p 4672)) (cc_3_144 (Nat.sub p 4608)) (Nat.blt p 4640)) (cc_3_143 (Nat.sub p 4576)) (Nat.blt p 4608)) (cc_3_142 (Nat.sub p 4544)) (Nat.blt p 4576)) (cc_3_141 (Nat.sub p 4512)) (Nat.blt p 4544)) (cc_3_140 (Nat.sub p 4480)) (Nat.blt p 4512)) (cc_3_139 (Nat.sub p 4448)) (Nat.blt p 4480)) (cc_3_138 (Nat.sub p 4416)) (Nat.blt p 4448)) (cc_3_137 (Nat.sub p 4384)) (Nat.blt p 4416)) (cc_3_136 (Nat.sub p 4352)) (Nat.blt p 4384)) (cc_3_135 (Nat.sub p 4320)) (Nat.blt p 4352)) (cc_3_134 (Nat.sub p 4288)) (Nat.blt p 4320)) (cc_3_133 (Nat.sub p 4256)) (Nat.blt p 4288)) (cc_3_132 (Nat.sub p 4224)) (Nat.blt p 4256)) (cc_3_131 (Nat.sub p 4192)) (Nat.blt p 4224)) (cc_3_130 (Nat.sub p 4160)) (Nat.blt p 4192)) (cc_3_129 (Nat.sub p 4128)) (Nat.blt p 4160)) (cc_3_128 (Nat.sub p 4096)) (Nat.blt p 4128)) (cc_3_127 (Nat.sub p 4064)) (Nat.blt p 4096)) (cc_3_126 (Nat.sub p 4032)) (Nat.blt p 4064)) (cc_3_125 (Nat.sub p 4000)) (Nat.blt p 4032)) (cc_3_124 (Nat.sub p 3968)) (Nat.blt p 4000)) (cc_3_123 (Nat.sub p 3936)) (Nat.blt p 3968)) (cc_3_122 (Nat.sub p 3904)) (Nat.blt p 3936)) (cc_3_121 (Nat.sub p 3872)) (Nat.blt p 3904)) (cc_3_120 (Nat.sub p 3840)) (Nat.blt p 3872)) (cc_3_119 (Nat.sub p 3808)) (Nat.blt p 3840)) (cc_3_118 (Nat.sub p 3776)) (Nat.blt p 3808)) (cc_3_117 (Nat.sub p 3744)) (Nat.blt p 3776)) (cc_3_116 (Nat.sub p 3712)) (Nat.blt p 3744)) (cc_3_115 (Nat.sub p 3680)) (Nat.blt p 3712)) (cc_3_114 (Nat.sub p 3648)) (Nat.blt p 3680)) (cc_3_113 (Nat.sub p 3616)) (Nat.blt p 3648)) (cc_3_112 (Nat.sub p 3584)) (Nat.blt p 3616)) (cc_3_111 (Nat.sub p 3552)) (Nat.blt p 3584)) (cc_3_110 (Nat.sub p 3520)) (Nat.blt p 3552)) (cc_3_109 (Nat.sub p 3488)) (Nat.blt p 3520)) (cc_3_108 (Nat.sub p 3456)) (Nat.blt p 3488)) (cc_3_107 (Nat.sub p 3424)) (Nat.blt p 3456)) (cc_3_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_3_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_3_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_3_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_3_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_3_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_3_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_3_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_3_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_3_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_3_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_3_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_3_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_3_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_3_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_3_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_3_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_3_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_3_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_3_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_3_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_3_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_3_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_3_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_3_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_3_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_3_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_3_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_3_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_3_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_3_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_3_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_3_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_3_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_3_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_3_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_3_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_3_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_3_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_3_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_3_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_3_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_3_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_3_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_3_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_3_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_3_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_3_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_3_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_3_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_3_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_3_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_3_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_3_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_3_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_3_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_3_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_3_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_3_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_3_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_3_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_3_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_3_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_3_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_3_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_3_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_3_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_3_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_3_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_3_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_3_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_3_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_3_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_3_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_3_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_3_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_3_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_3_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_3_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_3_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_3_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_3_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_3_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_3_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_3_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_3_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_3_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_3_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_3_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_3_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_3_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_3_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_3_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_3_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_3_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_3_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_3_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_3_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_3_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_3_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_3_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_3_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_3_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_3_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_3_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_3_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_3_0 p) (Nat.blt p 32)
def f_3 : Nat → Nat × Nat := unpackForestF 0xb1ca4bb34929b34925b34825b1ca49b1ca43b1c94fb32a5cb1c94bb3113eb31015b1c949b2f250b2f05cb2f050b1c947b2924eb29242b29241b29240b2b94cb2b940b2904eb2904db2904cb29a40b29042b1c945b2814cb25254b27144b2513cb25018b25944b25014b1c943b1c84fb2395cb1c84bb1c847b21241b2114db21141b1c845b2004cb1d154b1f044b1d03cb1d02cb1d844b1d024b1c843000b4fb19b46b1aa40b1a84cb19945b19845b13c5eb13b56b18244b1745eb17015b13939b1603db13935b15238b1413db14131b13835000b4baf7b4fb10239b11230b1103cb10135b10035af7b4eaf7a5baf7a53b0b929b0d82cb0b925b0c12cb0c120b0b825af7a51af795fb09a59b09855af795db08a6caf795bb06a60b0686cb06860af7957b04a50b0495cb04850b04264af7953b03230b02a44b0145eb0113eb01015af7951af785fafe259afe159afea50afe155af785dafd16caf785bafb260afb16cafb160af7857af9250af9150af905caf8164af803caf7853000b47af5b5eaf5b5caf5951ade456af4b46ade35eaf3941af3346ade238ade234af1815ade139aef93caef818aef814aec943aec81faee03caec81baec817aec813ade138aeb950aeac56aea83dade135ae9a41ae6346ae624fae602fae782cae602bae6027ae6023ade134ade038ae3456ae4238ae313dae3131ade035ae2041adeb46adea4fae0928ade82fade82bade827ade823ade034000b43ad7b48ad7b44ad7949adb144adb014ada943ad7948ad7945ad934fad7944ad7848ad7844000a4fac0c5fac0c57ad3344ad3245ad3145ad413ead3144ad3044ac0b5ead224cac0a4bac0a47aceb56ad0044ace94dace941ace84dac0a46ac0a3eacca54acc824ac092facba3cac092bac9b44ac9a44ac9844ac835eac8146ac8015ac0929ac0927ac624aac602dac0925ac512cac4a34ac0923ac082fac0827ac124aac2244ac112dac1121ac0825000a4babf15dabf151000a47a9ec5fa9ec57abc25dabc25cabc151a9eb56abb24ca9ea4ba9ea47ab835eab814dab8141ab804da9ea46a9ea3fab6a3da9ea3eab5246ab5139a9ea3da9e92fab3a3ca9e92bab2146ab2015a9e929ab0b58ab083ca9e927aaf938aa635aaae950aa6356aa624aaa6249aac34aaac346aa6248aa6241aaa248aaa240aa602eaa602daa824aaa8246aa602caa6a48aa6a40aa6022a9e925aa512caa2a34aa4124aa2954aa3124aa2814a9e923a9e82fa9e827a9f35aa9f24aa9f12da9f121a9e825000a43a9c949a9d04ca9c945a9735ea9b15da9b151a97356a9995ea99956a97139a97b5aa98034a97b52a97135000a3fa95b52a95951a8ac56a93456a93245a93129a93025a8ab5aa8fa45a91b44a8fa3da8f929a8f925a8f825a8aa5aa8b456a8b35aa8b245a8b23da8b129a8c02ca8b125a8b025a8aa52000a3ba89814a88939a88935a73c5aa86939a8703ca86935a73c52a84c52a84a4da84929a73a5aa83844a8245ea82456a8225aa7394da80a44a80844a7cb4fa7f234a7f024a7cb4ba7cb47a7cb43a7d136a7c94aa7394ca7a95ea7b05ca7a956a73941a7614fa7614ba7835ca7805ca76147a76944a76814a76143a73940a75019a7494aa7384ca73840000a37a7225ea72151a58456a6f346a6f149a7004ca6f145a6f045a5825ea6c95da6d814a6c951a6c85da58256a6a15ea6b05ca6a156a6a015a58129a67456a6725aa68024a67252a6702da58125a58028a62c56a62a5aa64128a64124a62a52a6292da62921a58025a61841a58b46a5894fa5894ba5ea50a5e85ca5e850a58947a5c93ca5c818a5c814a58943a5b93ca5881fa5a83ca5881ba58817a59124a58813a58024000a33a57148a21b5fa21b5ba21b57a53238a53234a53138a53038a53034a21b53a52144a21b4fa5145ca21b4ba21b47a4d34ea4ea38a4e834a4d342a4d251a4d05da21b45a4c35ca47c54a4b344a47a38a47a34a49b44a47934a47838a48344a47834a21b43a44b48a44b44a44948a44848a44844a21a5fa21a5ba21a57a42928a21a53a3fb48a3fb44a3f944a3f848a3f844a21a4fa3e344a3e044a3db5ca21a4ba3bb44a3b944a3b844a39b5ea39b52a39a46a39825a21a49a21a47a3825ca37354a37124a21a43a35b5ca35b54a21a3fa33c54a33b58a33a58a21a3ba2ec58a2ec50a2ea58a31148a2e94ca2e940a2f948a2e84ca2e840a21a37a2a454a2a26ca2a264a2a25ca2a254a2a028a2ab44a2a024a21a33a2184fa2895ca2184ba21847a26b4da26a41a21845a2584ca22154a2204ca24044a22044a23044a2203ca22034a2184300094f9e845fa202449e845ba1f26c9e8457a1c348a1c344a1c244a1c048a1c0449e8453a19458a19454a19254a19058a190549e835fa182349e835ba1726c9e83579e8353a14248a14244a14148a141449e834f9e834ba1025ca10250a1015ca10150a1005ca100509e8347a0ca38a0ca34a0c938a0c934a0c838a0c8349e83439e825fa07b45a07a49a07946a08b5ca08a50a0885ca07945a078459e825ea06156a061559e825d9e8156a03348a03344a03048a030449e814fa01b48a01844a00a5ca0093c9e814b9e81479fdb5a9fdb569fda419fd84d9e81469fc94c9fba549fb93c9e81439e813f9f835a9f83569f824a9f82469f80259e813e9f6a4c9f693c9e813b9f44589f44509f404c9f40409e81379f23489f213c9f203c9f12449f113c9e81339e812e9e801f9ec12c9ec05c9ee01c9ec0549ed01c9ec04c9ec0449e801b9e80179ea14a9ea1329e80159e901c9e89249e801300094b8efb5f9e693e8efb5e9e58249e4a499e48458efb5d9d7b4b9e21349e20389e20349d7a3f9e08289e08249d7a3b9d7a379d7a339d793f9dca4c9dca409dc84c9dc8409d79379d783f9d994c9d983c9da03c9d98349d783b9d78379d80249d78338efb5c9d2c6c9d635c9d2a389d535c9d2a349d435c9d28389d335c9d28348efb5b9d026c9d02609d006c9d00608efb579cdb5c9cda509cd85c9cd8509cd4648efb539cb35e9cb35d9cb1368efb529ca1478efb509c946c8efb4f9c746c9c71389c71348efb4b9c4b5c9c496c9c535c9c49608efb479be46c9be36c9c2b5c9be2389c1b5c9be2349c0b5c9be1389bfb5c9be0389beb5c9be0348efb439bd36c8efa5f9b8a5e9b8a5d9b8a5c9ba85c9b8a559b8a529b915c9b89368efa5e8efa5c9b146c9b14609b136c9b124c9b525c9b12449b3b5c9b3b509b10289b1b5c9b1b509b1a5c9b10248efa5b9acb6c9acb609af35c9acb5c9ae24c9ac86c9ad35c9ac8608efa579a846c9a84609a8b5c9a8b509a8a5c9a885c9a88509a83648efa5399e35e99e35d99e35c9a4a349a48389a483499e3599a305c9a305099e35599e35299e3519a113699e3509a025c99e25e99e25d99eb5099e12e8efa5299d04c99ba4699c24899b8258efa5198634f98634b99915c999150986347996a3899693899683899683498634398624b98623f98623b99314c99304c993040986237990a5499092499082899082498623398f35c98f35098614798612f98c34898c34098c03c98c03098612798602f98602b98934898934098913c98602798685498684c9868449868249860238efa5097d46c97d36c97d348983c5897d34498234898234497d260980b5c980a5097d14897f35c97f25097d04897da5c97d95097d0448efa4f97a46c97a36097b25097a12897a1248efa4b977b5c977a5097796c9779608efa4797646c97626c8efa4397246c97236c97405c9723649722609721389721348efa3f97046c9703609702608efa3b96f03496746896746096736c96726096c95096714c96b35c96b250967140969a5c96995096704c967b5c967a5096785c9670408efa3795d46c95d36095d26c96485c95d264963a5095d25c95d25496225095d12895d12495fb5c95fa5095f85c95d02895db5c95da5095d95095d0248efa3395ab6c95ab6095aa6c95aa608ef94f95625e95625295623595615e957a509561529561399560358ef94e953c6c953c60953b6c953b608ef94b950c5e950c52950b5e950b52950a5e8ef94994e36c94e36094e26c94e2608ef85f93d25e93d25d93d25c94b12894b12493d25994995c94995093d25593d25293d25194782693d25094615c94615093d15e93d15d94482693d15c94313c94313493d159941a5c941a5093d15594025c94025093d15293d15193d15093d04e93d03e93d0398ef85e93b35593ba4493b2598ef85d922b4f922a4f937b5c93792893824c937924922a4b922a47936024922a43922a3f922a3b922a3793225c932128932124932028922a3393023893023493003492294f92e93c92e93492294b92294792294392b35c92b23892b23492b03892293f92293b92293792293392292f92292b92635892635092603c92603092292792495c92495492292392284f92283f92283b8ef85c919c6c919c60919b6091996c91f25091f05c91984c91da5091d85c91984491bb5c91bb5091b85c91983c91a35c91a05c9198348ef85b910b6c910b60917b5c910b5c916b5c910b50915a5c910a6c91435c914350910a60912b5c912a5c910a5c91135c911350910a508ef85790c46c90c46090c36090cb5c90cb5090ca5090c85c90c1648ef8538f7b5e8f7b5d8f7b5c9092389090348f7b59907a5090785c8f7b558f7b528f7b519059368f7b5090425c9042508f7a5e90224c9022449020248f7a59900b5c900b508f7a528f7a518ff12e8f7a508fda508fd9508f794e8f79498faa5c8faa508fa95c8fa9508f785e8f785d8f835c8f83508f82508f78158ef8528f034f8f034b8f515c8f51508f03478f3a388f39388f03438f014f8f014b8f0b5c8f0b508f0a508f01478ef8500009478eea547a2c5f8ed9447a2c5b8ec96c7a2c578e83488eb13c8e83448e82448e98148e80488e883c8e80447a2c538e71448e44588e44548e42548e50148e40588e40547a2b5f8e31347a2b5b8e216c7a2b578e12347a2b538e00148df1488df1447a2b4f7a2b4b8da25c8da2508da15c8dc0148da1508da05c8da8148da0507a2b478d90148d61388d61348d78148d60388d682c8d60347a2b438d246c8d24608d236c8d23608d216c8d206c8d20607a2a578c3b5e8c3b528c3a5e8cfb508c3a528c3a4d8c3a458cc25c8cc2508cc15c8cc1508c395e8c395d8c724e8c72428c714e8c92408c71428c704e8c79408c70428c395c8c605c8c385e8c43508c42508c415c8c38527a2a568b8c5e8b8c528b8b5e8b8b528bf35c8bf3508bf25c8bf2508b895e8b895d8bb34e8bb3428bb24e8bb2428bb04e8bb0428b895c8ba05c8b885e8b915c8b88527a2a557a295f8b69518b69467a295e8b5a567a295d7a294f8b415c8b22568b315c8b22558b215d7a294d8af14f8afa508af85c8af8508af1477a294c8aa25c8ad94c8aa14c8aa1448aa13c8ab94c8aa0188aa94c8aa0147a294b7a294789fb5e8a6a388a6a348a68388a683489fb528a582489fa4189fa3d89fa398a29408a284c8a284089fa358a10288a102489fa3189f95689f84d7a294689e95c89c25689d95c89c25589c15d89c14e7a294589b14488134f88134b89834889814489804889804488124f88124b88124789612488124388123f88123b89294c89294089284c89284088123789102889102488123388114f88db5c88da5c88da5088d85c88d850881147887a4e887a4288794e88b24088794288793d88793588784e88824088814088784288114688114388113b88113388103f88103b88414088103788194488183c8820348818348810337a294488014c87a25487a15c87e94487a14c87d94487a14487c94487a13c87b94487a01887a94487a0147a294387895c8789547a293f87634887634487604887604486db5e86db5286db4e86db4a87294087284c87284086db4687102887102486db4286da4a86f84c86da4686d95686e24886d8257a293e86c95c863a5686b95c863a5586395d86394e86394d86914686394c86781886781486394a8639468639458659468639448640188640148639427a293d862148862144848b4f848b4b848b4785e23485e13885e13485e03885e034848b43848a4785c924848a43848a3f848a3b85914c85914085904c859040848a37857828857824848a3384894f85435c85435085425085405c85405084894784ea4e84ea4284e94e851a4084e94284e93584e84e84f24084f14084e84284894684892b84892384882f84882b84ab4884ab4084a93084882784904c8490448488237a293c840a54840a4c84693c84095c84593c84095484414484413c84093c84294484293c84081884114484113c8408147a293b83f9547a293783e95c83725683d95c83725583715d83714d83b13c83b01483714a83714683714583814d83814683814583714483713e7a293583394f83535c83505c8339478341448339437a293483294482925c82925483113c82924482915c82f93482915482e14c82e14482914c82d14482913c82b94c82b94482901882994c8299448299348290147a293382626482615c82615482614c8261447a292f825154823a5d82395582392d7a292e81a25681a25582194481a15e81a15d81a14d81a14681a14581e94581a14481a13e81c94c81c94481a13d81b94581a13c81a94481a1357a292d812a5c812a54812a4c812a4481713c81295c81593c81593481295481414c81414481294c8131448129447a281f80ea5c80ea5480ea4c80f14c80f14480f13c80e92c7a281b80d95c7fea5680c95c7fea557fe95d7fe94e7fe94d7fe94c80993c7fe94a7fe9467fe9458079467fe94480693c7fe9427fe93e80494c8049447fe93d8039467fe93c80214c8021447fe93580094c8009447fe9327ff1447ff13c7fe92d7a281a7f734f7f734b7f73477faa387fa9387fa9347fa8347f73437f714f7f714b7f7b5c7f7b507f7a507f71477a28187f495c7f49547f494c7f49447a28177f385c7db2567f285c7db2557db05d7db04e7db04d7f01467db04c7ee03c7ee0347ee01c7db04a7db0467db0457eb14d7eb1467eb1457db0447e903c7e90347e901c7db0427db03e7e704c7e70447db03d7e61467db03c7e404c7e40447e401c7db03a7db0367e204c7e20447db0357e014d7e01467e01457db0347de84c7de8447db0327dc04c7dc0447dc03c7dc0347db02d7db01e7a28167d825a7d82567d814a7d89447d81327a28157d69487d69447b034f7b034b7b03477d2a387d2a347d29387d29347d28387b03437cfb487cfb447cf9487cf9447cf8487b024f7b024b7b02477cd1287cd1247b02437b023f7b023b7c994c7c99407c984c7c98407b02377c80287c80247b02337b014f7b014b7b014a7c3b5c7c3b507c3a5c7c3a507c385c7b01477bd34e7bd24e7bd2427bd14e7c0a407bd1427bd13d7bd1357bd04e7bda407bd9407bd0427b01467ba84c7ba8447ba83c7ba8347b01437b004f7b003f7b003b7b81407b00377b59447b583c7b60347b58347b00337b002f7b002b7b2b487b2b407b29307b00277b104c7b10447b00237b001f7a28147af0447a325c7ae04c7a32547ad0347a324c7ac01c7a31247aa93c7aa8147a305c7a913c7a90147a30547a714c7a71447a70147a304c7a59447a58147a30447a394c7a39447a393c7a301c7a28130009437a135e7a1151775c5679fb4679f845775b5e79e85d775b5679d94179d346775a38775a3479945479936c79936479a34479923879923477595f797b48797b4477595b78ec6c78eb5c78eb5479523478ea6079435c78ea38792b50792a5c78ea34790a5479092879092478e86c78f23878f03478e86077595778834878834478c23878c23478815478b23478813c78a238788018788a38788a3478801477595378314f78314b78535c78525078505c78314778394478393c783143775838780c56780b5a781238780b5277583577f84177634677624f77624b77d85c77624777c12877c02477624377b34477604f77604b778b5c778a5077895077604777704477702c77604377602777583400093f774a54701c5f77034977024a770246771b4077184c770245770146770045701c5e76f26c701c5776bb4876ba4576ba4476b94576b84576b844701c5276935476a014769138769134701b5b766a38766a34766938766934701b5376545a765352701b4976135e76123576113576103576192e761922761034701b41701a5f701a5b759c5e75e34875e044759c52759b4975c834759b4175b34875b04475994d759945759925701a5a757b6075786c757860701a57749c5e749b5e749b5275535c749b4e75335c753238753034749b42749a5e751b50749a52749a3974f24c74f94074f024749a3174da5c74d95074995e74995d74c25074985e74a35074a25074a15c749852701a5674794c747818747814701a53744c5e744b48744945744845744844701a4d74346c74326870195f73e35d73e35573e24973e15a73e15973e15173e14a73e14673e04570195e73c26c73c15473c13c70195b73445e739b48739a44739844734452734349738034734341736b4873684473424d73414573413e73412d73401570195a73246c73245c73225870195772645e72635e73035c72634e72634d72634572d23872d13472d03472634272625172623972aa5c72a82472623172614972614172735c72734c72723872703472613d72605d70195672515c721a6472415472195472194c72193c72181872181470195371325a72015c71325671315d71314571313e71d94471313d71c14a71c14671313c71b14471313571994471993c71312d71814471813c71301a71584471583c71583471582c71301671301571394a713946713014701952701946711c5870193f710a4470b35a70f84470b25e70e82470b25a70b25670b25270b15a70c14c70b15670b02570193e70193370994c70181f70893c70792c70784c70181b701817703a5a703a5670395a70493c70395270393270181570281c70212470181300093b68ec5f6fdb466fdb456fda496fd9466fd9456fd84568ec5e6fc56c6fc35c68ec5b6faa396fa83568ec5a6f8a606f886c6f886068ec576ecc5e6ecb5e6ecb5d6ecb5c6f5a5c6eca5e6f4b5c6eca526eca516eca506f29506ec95e6ec95d6f025c6f015c6f01506ec85e6ec85d6ec85c6ed35c6ed2506ed15c6ec85268ec566ebb5c6e95646e935c6e92386e90386e903468ec536ddb5d6ddb456e73446dda3a6dda396dda386e52446dda366e3a446e39286dd9366e1b446e1a386e19346dd83a6df2446df1286df1246df0246dd8366dd8356dd83468ec526dac686dac606dac586da9586da95468eb5f6d645e6d8a386d88346d64526d63566d634e6d634c6d613968eb5a6d34606d34586d34506d316c6d316068eb576ccb526ccb506ccb4e6ccb496cf35c6cf2386cf0346ccb426ccb416cc95e6cc9526cc95168eb566cb25c6cb25468ea5b6c7a5c6c984c6c7a546c7a446c79286c792468ea5368ea4b68ea436c24566c23526c225e6c225a6c22566c30246c22526c202568ea416c04686c04606c035468e95f6bea486be8446be15c68e95b6b545e6bc2386bc0346b54526bb34c6b535a6b53566b52416b51566b514e6b7a486b78446b514d6b694c6b51396b594c6b513168e95a6b046c6b04646b04586b04506b23506b036c6b02606b006c6b006068e9576a245e6a23526a234e6a23496ac25c6ac1286ac0246a23426a23416aaa506a225e6a22526a923c6a224a6a82506a22466a215e6a63506a62506a21526a21316a4a506a205e6a2b506a2a506a29506a205268e95669e95c69e94469e93c69e92c69e81869e81468e95368e93b69845e69c34869c04469845269834169825a69825669815a698b4069894869815668e93968e84f69345e69345669335a69335669324969315a69315669313968e84d69115c69184c69103c68e84b68e84768f84c68f15468e84300093768d34068d04c68aa4568a94668a94468b24c68a84566c45e68995466c25f68894c68825466c25b68546c68536068516c68506c68506066c257682a54682a4c68282868282466c25368194467c45e68034868004467c45267c25a67e25067e05067c25667c14e67c14c67c04d66c24567915967a81467915167914967904566c15e67334e67315167314967681467314167435067503467434067414867313567305d66c15666ec5e66ea5a66ea5666e95e66e95a66e95666e95266e94566c12e66c95a66d13c66c95266c015000933668b5866a824668a58668a546689586689545fcc5f66626c66626066616c6661605fcc576651285fcb5b662a3566292a6629296629265fcb5a66125d6611515fcb566601285fcb5365e45465e36865e0545fca5f64f34a64f34664f34564f34465b34464f25a64f25964f251658b48658b4464f24a657a3464f24665623465613864f14665434865434465424864f04a651a38651a3465193865183464f04664f04564f94a64f94664f0445fca5e64cb6c64ca5464c92464c8245fca5b64324d64324664324564324464934c64934464323d643126646a4c646a44646a3c64302a64494c64494464493c6430266430256430245fca5a6423585fca5763f45e63f35d63f24963f24163f05d5fca5663e25c63d36463d1245fca5363835a63ba5c63835663825d63824663823d63915c6381266380255fca525fca4b63245663235a63584463225e63482463225a63225663225263223d6320255fca4a5fca4763084462cc5e62cc5a62cc5662cc5262cb5e62cb4e62ca5a62c84d5fca4662ab5862aa6c62aa645fc95f5fc95b622b5a622b56627b44627844622a5e622a52622a4a622a4662293962293162292662334862303c6229255fc95a61f46c61f360620a5061f25c61f25461f06c5fc95760645e60635e60635260625e61c35060625260624a606246619a5c61995060615e617b5c617a3461783460614e60614d60eb4e60eb4d60ea4e60ea4260ea3a60ea3660e94e612a4060e94260e93a61112460e93660e83a60f12460f02460e83660614c60614560614260c94c60613a60613660a25060a05c60a03c60605e606b5c606b50606a5060724060714060694c6060525fc95660415460414c6040145fc9536033585fc94b601b50601a445fc9475fc82f5fc8275fd35a5fd25a5fd2525fd24a5fd15a5fd1565fc82500092f5fb3485fb03c5fa2355fa1365e93525e925f5f894c5e925b5f6c6c5f6b605f686c5e92575f43645f41545f414c5f40145e92535f2b445f28445efb5e5efb525efa5a5f0a4c5efa565ef9365e923d5ee1595ee1515e915e5ea2425ea1495ea1415eaa5c5eaa4c5ea9485ea12d5e91565e912e00092b5c1b5a5c1b525c1b485c1b405e3b525e3b485e3a3d5e3a3c5e43485e39295c1a5a5dfb685dfb605dfb585dfb485dfb405e03485dfa585c195f5ddc585ddc505dd94c5c195b5dcb485d546c5d53605d53585d53505da2505d53485d925c5d53405d7b485d7b405d52605d5a585d5a385d5a305d506c5c19575cdc585cdc505cda645d2b405cd9545d13485d11545cd94c5cfb485cfb405cd93c5ce3485ce3405cd8145c19535cc8195c714a5cb9485c704f5c704b5c9b5c5c99505c70475c78445c783c5c782c5c70435c183c5c214f5c214b5c435c5c42505c405c5c21475c29445c293c5c21435c18300009275bf2585bf2545bf1585bf154522c5f5bbb605bba6c5bba605bb96c5bc0145bb960522c575b83445b82455b82445b81455b81445b8044522b5e5b6b4c5b6a34522b5b5b5a34522b535b4a4c5afb465afa3a5afa365b1b485b193c5b183c5afa355af9365b023c5af835522b525aea505ad4565ad9345ad352522b4a5aa4525aa24d5aa24c5aa14d5aa04c522b465a9154522a5f522a5b5a6b445a69445a68445a0b5e5a0b525a0b4a5a424c5a404c5a0b465a0a3d5a1b485a193c5a183c5a0a355a0926522a5a59ec6c59e96c59e86c522a5759045e59035e59035259c25c59025e59b350590252598b5c598a3459893459883459024e597a5c59024259023a595b5059583c59023659495059015e59015d592a5059295c59005e590b5c590b50590a50590052522a5658e25458e23c58e024522a5358d458522a4b522a47589b52589b4858993d58993c58983c522a3558836058826852295f580b5d580b55580b45580a59580a51580a4958095a58095958294458281458095158094a58094658084552295e57e26c57e14c57e13c57e12c52295b57c34457c24457c044573b5e573b52573b4a579a4c57984c573b46577b4857793c57783c573a3557395657394657393e57393d57392e57392d57381552295a57136057135057126457125852295755fc5e55fb5d55fb4d56e95055fb4555fa5255fa5155fa5056b23456b13456b03455fa4e56a12855fa4956925c55fa4255fa4156794056734455fa3a56535056513c56503c55fa3655f94956314456301455f941560a50560a40560a3856082c55f92555f85d52295655e95c55a26455d95455a15455c95455a14c55a13c55a12c55a95455a01452295354725a55895c54725654715e54715d54714d54714655595c54714555414a55414654714454713e55214c55214454713d55094a55094654713c54712e54e94454e93c54712d54c94c54c94454c93c54701a54985c54984c54984454983c54982c54701654701554794a54794654701452295254614c52294b540a5a540a5654095e54095a54095654213c54201454095254093d54081552294a53fb48522947536c5e536c5a53d25053d05c536c5653ba3853b834536c5253a35053a250536b56536b4e53695a53695653793c53693953684d52294652293f53035a534b4453025e533a4453025a53025653025253015a53114c53015653013152293e52eb4452e84452835e52835252834a52834652825a52825652815a52a23452a03452924c52914852815652803552293d52281f52281752334a52325a52325652315a52414452315252314a5228150009234d5b5f4d5b5b4d5b5751f23851f13851f1344d5b5351e0444d5b4f51d45c4d5b4b4d5b47518b4e51aa3851a934518b42518a5151895d5189514d5b45517b5c513c54516b44513a385139385153445139345143445138344d5b434d5a5b4d5a534d5a4b50fb5250fa4650f92950f9254d5a4950e8244d5a4350cc5450cb5850ca584d5a3b509c54509a5c509a5450a3445098244d5a334d595f4d595b506b6c506b60506a604d595750494c50494450493c4d59535038444d594f502a5c4d594b4ff25e50094450093c4ff2524ff1464ff13e4d59494fd36c4fd3604fd2604d59474f2b5e4f2b5d4f2b5c4f2b524fa25c4f2a5e4f8b5c4f8b504f2a524f2a514f2a504f294e4f59344f592c4f29424f325c4f32504f315c4f31504f285e4d59454f195c4eda544ed94c4f01444ed9444ef1444ed93c4ee1444ed8144d59434e9c544e9b5c4e9b544eb3444e9a384ea3444e98344d593f4e6a584e6a544e695c4e69584e69544d593b4e1c584e52504e1c544e42384e1c504e1b544e19584e19544e184c4d59374df16c4df1644df15c4df1544d59334da3584ddb444da25c4dca444da2584da2544da1584da1544da0244d592f4d62584d62544d616c4d61644d615c4d61584d61544d592300084f4b5c5f4d41444b5c5b4d316c4b5c574d0b484d0a484d0a444d09444b5c534b5a5f4cf1244b5a5b4ccc6c4ccc604ccb604cc96c4b5a574ca25c4ca2544ca24c4ca1244b5a534c83484c81444c80444b5a4f4c69244c68244b5a4b4c585c4b5a474c41244c40244b5a434c13454c235c4c22504c11454c10464b595e4b58564bcb5a4bcb564bea384bc94d4bc9414bc9394bc9314b58464b8a5a4b8a564ba93c4b894a4b89464b91444b885e4b582e4b624a4b62464b615a4b61564b582600084b465b5f4b2a494b29494b32404b2945465b5d4b1c6c465b5b4afa604af96c4af960465b574adb5c4ada504ad9504acc644aca38465b534abc6c465b4f4aa46c4aa034465b4b4a8b5c4a886c465b474a636c4a62384a61384a6134465b43465a5b465a534a394c4a39404a1a464a19294a22484a1925465a514a03604a0024465a4b465a4349e46c49e260465a3b49946c49936049926c49b15c49b150499264499b5c499a50499024465a3346595f49734549724946595d49626c46595b49436c49436049426046595749235049225049215c491a6446595348f94648f93e48f81646595148ec6c46594f48ca6c48ca6048c81446594b486b6c486b60486a60489a5048995048695c48835048825048695048704048686c46594748416c48414c48414448413c46594347f36c47f36447f23848192847f16c480a3847f16047f85047f03446593f47c46c47c16c47c16447c16047c01446593b47a46c47a46847a46046593747546c47526c47526047516c47725047516447515c47515447501446593347226c47226447226047216c47216046592f46b36046b26c46b26046b16c46f35c46b16446e14446b16046b15c46c94046b15446ba5046b01446592346584f466235466139466051466a5c46695046714046684046603546584e0008474649543fc45f4638443fc45b46286c3fc45745f34846102445f24846003c45f24445f1443fc45345e1543fc25f45d0243fc25b45a46c45a46045a36045a16c45a06c3fc25745904445625c45804c45625445703445624c4561243fc2534543484541444540443fc24f4530243fc24b45195c45185c3fc2474508243fc24344e95144e85e44e85c3fc15644d8463fc05e44894f44894b44b25044b05c44894744914444913c4490144489433fc04c44135e44623844613844613444135244523844114d441141443a3844113d4411394411354411314410563fc04644004443534f43534b43e84443514f43514b43c35c43c25043c05c43514743a14c43a13c43a014435143438a3843883443513f43513b43704c4351374351334358414350463fc04443404442634f42634b42634743113843113443103442634343004442614f42614b42d35c42d35042d25042d05c42614742b14c42b14442b014426143429a3842983442613f42613b42804c4261374261334268414260463fc03c42114f42114b423b5c42385c42114742194442193c4218144211433fc03441aa5e41e94c41e94441e93c41aa5241da3841aa4e41aa4a41aa4641aa4241a94a41a9463fc02e40eb4f40eb4b40eb4741723841713441703440eb43414b5c414b50414a5041485c40e94741214c41214441213c41201440e943410a3841083440e93f40e93b40e93740e9333fc02c40724a40724640715e40b14c40b14440b13c40715240a23840714e40714a4071464071424078504070563fc0264060443fcb4f3fcb4b3fcb474032384031384030343fcb434020443fc94f3fc94b4002384000343fc93f3fc93b3fe84c3fc9373fc9333fd0413fc8463fc0240008433fab5e3fa9513db4563f83463f81493f8a403f81453db35e3f695d3f69513db3563f54543f53543db15f3f41443db15b3f1c6c3f1b6c3f1a603f186c3db1573ef1543ef1443ef13c3ef0143db1533eb45e3eb25a3eb2563eb15a3ec35c3eb1563eb1453db1493e625a3e92503e905c3e62563e615e3e615a3e61563e693c3e61523db1393dfc5e3dfc5a3e42503dfc563e32383dfc523e21503dfb563df95a3e09503df9563df9393db1353ddc543ddb6c3ddb643db05f3dbc6c3dbb5c3dbb543db05700083f3da1543b9c5f3d916c3b9c573d79543d78543b9a5f3d68243b9a5b3d446c3d43603d416c3d406c3b9a573d1a543d1a4c3d19243d18243b9a533d09243b9a4b3cf95c3b9a473ce1513ce05e3b99563cab5d3cab553ca9493cba503ca9453ca8463b985e3c834d3c83453c815d3c81513b98563b98463c1a5a3c5b5c3c5a503c1a563c1a4a3c1a463c195e3c195a3c19563c213c3c19523b982e3ba25e3ba25a3bfa503ba2563be93c3ba2523ba15a3bd2503ba1563ba14a3ba1463ba9503ba8503ba0563b982600083b31c45f3b4b463b4b453b4a493b49493b62403b49453b48463b484531c45e3b356c3b335c31c45b3b0a393b193c3b09393b093531c45a3aea603ae96c3ae96031c4573a2c5e3a2b5e3a2b5d3a2a5e3abb5c3a2a523a2a513a2a503a915c3a91503a295e3a295d3a295c3a635c3a625c3a62503a29523a29513a29503a39503a38503a285e3a285d31c4563a1b5c39f56439f35c39f23839f13839f13431c453390b5d390b4539d344390a3a390a39390a38390a36399b44399a38399a3439093a390939390938396a44396928396924390936390935393a39393a3139382e39382239093439124439112839102839102439083631c45238ec6838ec6038e85431c35f38ac5e38ca3838c93438ac5238ab5638ab4e38a93931c35a388c58388c5038886c31c357382b52382b4e382b4938535c385238385134382b42382b4138295138285e38285231c35638025c38025438024438002431c25b37ca5c37e14c37e14037ca5437ca4437c82431c25331c24b31c24337645637635237625e37625a37625637792837792437625237612937612531c241373458374a5037345437335437305431c15f37223837115c37115431c15b36e46c36e46036e36c36e26036e06c31c15736b15c36b15436b14436b13c36b01431c15336a23831c14f35dc5a36835c36815035dc5635db5e366a3835db5a35db5636523835db5235da3a35da3936234a36294036234635da3835da3635d95e35f14435f12c35f01435d95235e12835d83631c14d35ba5c35c14c35b93c31c14b31c14735a14c359a5431c14335325e35724435723c35702435325235315e35315a35525035315635413c35315235313e31c14135125c35125035101431c13b34845e34eb4834ea4434e94434845234834134825a34cb5034825634824e34b34834824d34824234815a34815634801a34801631c13934614c34614034605c31c13734514434045e343b48343a44340452342b4834024d341b5034015634014e34012e31c13133bb5033ba5c33ba5433ba5033ba4433b95c33b95033b82431c12f335a5c335a5033595c33595433815c33815433595033713033594433614033581431c123333c68333c60333b5431c05f32c45e331a3833193432c45232c35a32c35632fa3832c14d32c13932c13132c05632c04e32c84c32c01e31c05a32946c32946432945832945032936c31c05731cb5231cb4e31cb49325a5c32592832582431cb4231cb4131ca5e31ca5231ca4a31ca4631c93131c85131fa5c31f92832012831f85031c83d31e85c31c82931d15031d04431c82131c05600083731b0542cd25f31a0242cd25b31746c31883431736031716c31706c2cd25731425431583431424c3141243140242cd2533130442ff34f2ff34b31025031015c31015031005c2ff34730f02430da3830d93830d9342ff34330c8442ff14f2ff14b30935c30935030a02430925030905c2ff14730614c30614430702430613c3060142ff143305024304a382ff13f30313c3030142ff13b30204c2ff1373012442ff1332ffa462ff8292ff03e2cd1442fc15d2fc1552fc1492fca502fc1452cd05e2f495d2fa93c2f49512f494d2f49452f52492f52412f52392f70242f52312f50412f503d2f50352f48342cd0562ef14f2ef14b2f1b5c2f1a502f185c2ef1472ef9442ef93c2ef8142ef1432cd03c2db94f2db94b2ec35c2ec2502ec05c2db9472ea1442ea13c2ea0142db9432dc23f2dc23b2e71402e704c2e70402dc2372e51282e50282e50242dc2332dc03f2dc03b2e224c2e22402e21402dc0372e003c2e00342e002c2dc0332df1282dc02f2de02c2dc02b2dc0272dc9342dc0232db8342cd0342d225a2d22562d215e2d215a2d8a502d21562d793c2d21522d294a2d62402d29462d293e2d29322d284a2d28462d283e2d28322d20442cd02e2cda5e2cda5a2d02502cda562cf13c2cda522cd95a2cd9562cd0260008332cb3582cb2582cb05429ec5f2c9a602c986c29ec572c7a462c79292c782629eb5a2c64562c625a29eb4a2c234a2c22462c223d2c21292c21252c293c2c202629ea5a2be35a2be2462be23d2be1292bf2482be1252be02629ea522b6c562b6b5a2bb3542bb1482bb1442b6a5e2b99282b99242b6a5a2b6a562b6a522b6a3d2b69292b692529ea4a2b4b582b4a582b485429e95f2b393c29e95b2b146c2b13602b12602b106c29e9572ae9542ae94c2ae93c2ae81429e9532ac4582ac3582ac13c2ac01429e94b2aa3502aa2502aa05c29e9472a53522a534a2a525a2a52562a515a2a51562a514a2a51462a501629e93129f25229f24a29f23a29f1422a214c29f13a29f05129f9502a003029f84429f02129e85600082f29d85428b25f29c82428b25b29a46c29a36029a16c29a06c28b257297a54297a4c29792429782428b25329594929635c29594528b05e29415d29415128b05629025a29025629015e29015a29015629094429015228b02e28ba5e28ba5a28e35c28ba5628d14428ba5228b95a28b95628b02600082b28a14428912928912524ab5a287129287a4828712524ab5224ab4824ab4028335228334828323d283b4828312924aa5a280358280348280340280b4828025824a95f27e45827e45027e14c24a95b27d34827746c27736027ba5027734827aa5c277340279348279340277260277a38277a3027706c24a957270458275934270450274b40270154273a4827014c27234827234027013c270b48270b4027001424a953268b5a26eb44268a5e26da44268a5a268a56268a5226895e26895a26ab5c26895626914426901426895224a93d267926261a4a265b44265a4826584426194f26394426393c26381426194b26194726213c26194324a93c25a25e25a25a25f35c25f05c25a25625da4425d82425a25225a15e25a15a25bb5c25a15625a94425a15224a93125494f25494b25735c25725025705c25494725514425513c25501425494324a93024b35224b34825234825223c24b25a250a50250a3824b25624b23d24b23c24e34824e23c24b15a24c25024c23824c12c24b15624b13d24a92100082724915424905420245f24736024716c24706c20245724595424585420225f24482420225b243844241c6c241b6024196c24186c20225724084c23ea5423ea4c23e92423e82420225323ca4c23c92423c82420224b23b15c23b05c20224723995123985e20215623534523515d237a5023515523514923635c23514523504620205e231b5d23195d23314423195123194d23194520205622c14f22c14b22eb5c22ea5022e85c22c14722c94422c93c22c81422c14320204c221c5e221c5a22925022915c229150221c56227238227138227134221c52221b5e225a50221b5622194d22194122393c22193922293022193522185620204622084420f34f20f34b21da5021d95c21d95021d85c20f34721ba3821b93821b93420f34321a84420f14f20f14b217b5c217b50217a5021785c20f14721514c21514421513c21501420f14321423820f13f21293c21281420f13b21184c20f137210a4420f13320f84120f04620204420925a20da5020925620915e20915a20bb5c20915620a94420915220914a20914620202e202a5e202a5a20735c202a56206144202a52202a4a202a4620295a2029562031502028562020260008231ffa581ffa541ff9581ff95415445f1fe93c1fd1481fd1441fd04415445b1fb16c1fb1601fb06c1544571f7b481f7a481f7a441f79481f79441f78441544531f69441f51381f51341f503415435b1f2a381f2a341f29381f293415435315434b1f01381f01341f003415434315425f15425b1ec1251ed0441ed03c1ec01a1ec01615425a1ea46c1ea4601ea3601542571e1c5e1e1b5e1e1b521e1a5e1e73501e1a521e5a501e59501e195e1e195d1e405c1e185e1e235c1e23501e22501e18521542561df95c1df9541df94c1542531deb4815424f15424b15424715424315423f1542331db26815415f1d73451d72491d715a1d71591d71511d714a1d714615415e1d5a6c1d581415415b1d31461d313e1d312d1d301615415a1d22581541571cec5e1ceb5d1cea511ce9491ce9411ce85e1541561cd95c1caa641ca95c1ca9541ca94c1cb1541ca8141541531bc25a1c915c1bc2561bc15d1bc14d1bc1461bc1451c594a1c59461bc1441bc13e1c394c1c39441bc13d1c214a1c21461bc13c1c11441bc1351bf9441bf93c1bc12d1bc84c1bc8441bc83c1bc8341bc82c1bc0161541521bb34815414f1b8a5c1b994c1b894c1b881415414b1ae25a1b715c1ae2561ae15e1b593c1ae15a1ae1561b413c1ae1521ae13e1ae13d1b194a1b19461ae13c1ae1351b023c1ae12d1ae83c1ae82c1ae01615414a1541471a4c5e1a4c5a1a4c561ab2381a4c521a4b5a1a4b561a913c1a4b4e1a4a411a4a391a70241a4a311a495a1a49561a49391a49311541461a394c1a2a541a281415414315413f1a1024199b5a1a0024199b4219f344199a5e19e244199a5a199a56199a52199a4a199a4619995a19a94c19995619993115413e198814154133191b4a191a5a191a5619195e19195a19195619494419195219194a19194619193d19203c19181615413218f25818f25418f16c18f16415405f18734518724918715a18715618714a18714618ab5c18aa5018714518705d18705618705518704a18704618704515405e184a6c184a6018495c184954154057183814178a5a18285c178a5618181417895a17895617884617e14a17e14617e04a17e04617884417b94a17b94617b84a17b84617883c17882617984a179846178824178816154052176a48176a4417695415404f17225a17225617215a17215617384417205e17202617201615404a16fa5c16fa5017013016f944154047163c5e16d23816d13416d034163c52163b5a16b85c163b56163a4116395a169b5016395616394e16823816394d16394216393916393116385a16385616384d16383d16383515404615e35a15e34a15e25215e24a15e15a15e15615e13115e05a15e05615e03d15403e154a5a154a5615495a15495615a95415a84415485e15484615614a158a4015614615613e15613215604a15604615484415482615481615403200081f1529541528540ffc5f1518440ffc5b14fa6c14fa6014f86c0ffc5714cb4814ca4814ca4414c94414c8440ffc5314b9540ffa5f0ffa5b14a04414746c14904414746014803414736014716c0ffa57144a5c144a54144a4c1449240ffa531433481431440ffa4f0ffa4b14195c0ffa47140b540ffa4313f15113f05e0ff95613d15a13d15613d0160ff92e13934513915d13915513904613985413984413901e0ff85e13735d13714d1371450ff85613194f13194b13435c13425013405c13194713214413213c1320141319430ff84c12945e12945a12945612f23812945212935e12935a12935612c23812c13412935212b23812913d12913512905612901e0ff846128044117b4f117b4b12615c126150117b47123a38123938123934123834117b4312284411794f11794b12035012025012005c11794711e14c11e13c11e01411794311ca3811c83411793f11793b11b04c11793711793311984111784611804a11804611781e0ff84411684410634f10634b11495c11495010634711223811213811213411203410634311104410614f10614b10eb5c10eb5010e85c10614710c94c10c94410c81410614310b83410613f10613b10a04c10613710924410613310804110604610684a10684610601e0ff83c10094f10094b10335c10325010305c10094710114410113c1010141009430ff8340ff82600081b0fba580fda400fd84c0fba540fb9580fb9540fb854049c5f0fa2480fa244049c5b0f8a6c0f8a60049c570f53480f52480f52440f51480f51440f5044049c530f3a380f3a34049b5b0efa380f1a480f182c0efa340ef9380ef9340ef834049b53049b4b0eca380eca340ed0200ec834049b43049a5f0e7b450e7a490e79460e935c0e92500e79450e78460e7845049a5e0e636c0e613c049a5b0e49460e493e049a5a0e2c6c0e2c600e2b60049a570d6c5e0d6b5e0d6b5d0d6b5c0d6b520df25c0d6a5e0ddb5c0ddb500d6a520d6a510d6a500db2500db1500d695e0d695d0d825c0d82500d815c0d81500d685e0d685d0d685c049a560d595c0d33640d315c0d31540d314c0d313c049a530c595d0c594d0c59460c59450c59440c593e0ce94c0ce9440c593d0c593c0cd1440c59350c592e0ca94c0ca9440ca93c0c59250c91440c913c0c59220c604c0c60440c603c0c60340c60240c5816049a520c4b48049a4f0c3b480c335c049a4b0bb45e0c0b480c0a440c08440bb4520bb3490bf0340bb3410bb15e0bb15a0bb1560bc13c0bc0140bb1520bb13e049a4a049a470b0c5e0b0c5a0b7a500b795c0b785c0b0c560b6a380b0c520b5b4c0b0b5a0b4b500b0b560b0b4e0b0a410b094e0b22380b094d0b084e0b084d049a460af94c0aeb540ae93c049a43049a3f0a735a0acb440a725e0ab2440ab0240a725a0a72560a72520a8a5c0a8a540a724a0a72460a7026049a3e049a330a03520a034a0a015e0a015a0a01560a21440a213c0a20140a01520a014a0a01460a013d049a3209e26809e26009e05404995f09c94409c93c09c13c04995b09325e09a14409a13c09325209324a09894c09324609323e09323209315609312e09514409513c09312d09301e09382c09301204995a08f46c08f46008f36008f25808f25008f94008f06c049957080c5e080b5e080b52080a5e08c350080a5208a35c08a35008a25008095208094e08094908715c08713408712c08094208094108093a08535008093608414c08092e08092208285008085e08135008125008085204995607d95c07d95407d94c07d93c07d92c04995307ab4807c34807aa5807b14807a84404994f07935407913c04994b077a4807785c04994707694c075b5407593c04994307424007403404993f07334c04993307026807026007025807015807015404985f06825e06e14406e13c06825206824a06c84c06824606815a06815606805606802e06904a06904606802c06801e04985a06326c06635c06625006326406326006325806325006316c06316004985705715205715105715005714e05714905e85c05e83405e82c05714205714105713a05cb5005713605b95c05712e05712205705e05705205705105895005704a057840057046049856054a58054a4805494805494404984f05225405224805215c05215004984704981f04a25e04f84404f83c04a25204a24a04a24604a23e04a23204a15a04a15604a05a04a94004a84804a05604981e00081704885400145f04714404704400145b044a6c044a6004496c04486c001457041b48041a48041a4404194404184400145304085400125f03f81c03f12400125b03c46c03c46003c36003c16c03c06c001257039a5c039a54039a4c039924001253037b4803794403784400124f03692400124b03585c00124703435403412400124303315c030345031b5c031a5003014503004603004400115e02f04402945e02da3802d93402945202935a02c15002935602b23802914d02913902913102904e00114602804401fa5e02694402693c01fa5201fa4a02504c01fa4601f95a02335002325001f95602223801f94e02124401f94201f82e01f82c00112601bb5d01bb5501bb4501b95901c94401b95101b94900105e01135d01134d01134501115d01835c01825001115501115101114901614401114101104e01435001424401103601195001283401194001184801101600105600a45e00a45a00ea5000e95000a45600d23800d13800a45200a35a00a35600a14100a13900a131001046001a5a001a5600195e00195a00195600594400593c00581400195200493c00194a00194600304400185e00184600181600102e00081300001f 13 11
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 5741 bds_3 (dagTraceF m_3 s_3 8 f_3) (cur_3 0) s_3 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_0 : treeBlockF 0 32 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_1 : treeBlockF 32 64 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_2 : treeBlockF 64 96 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_3 : treeBlockF 96 128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_4 : treeBlockF 128 160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_5 : treeBlockF 160 192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_6 : treeBlockF 192 224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_7 : treeBlockF 224 256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_8 : treeBlockF 256 288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_9 : treeBlockF 288 320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_10 : treeBlockF 320 352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_11 : treeBlockF 352 384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_12 : treeBlockF 384 416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_13 : treeBlockF 416 448 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_14 : treeBlockF 448 480 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_15 : treeBlockF 480 512 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_16 : treeBlockF 512 544 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_17 : treeBlockF 544 576 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_18 : treeBlockF 576 608 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_19 : treeBlockF 608 640 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_20 : treeBlockF 640 672 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_21 : treeBlockF 672 704 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_22 : treeBlockF 704 736 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_23 : treeBlockF 736 768 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_24 : treeBlockF 768 800 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_25 : treeBlockF 800 832 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_26 : treeBlockF 832 864 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_27 : treeBlockF 864 896 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_28 : treeBlockF 896 928 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_29 : treeBlockF 928 960 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_30 : treeBlockF 960 992 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_107 : treeBlockF 3424 3456 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_108 : treeBlockF 3456 3488 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_109 : treeBlockF 3488 3520 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_110 : treeBlockF 3520 3552 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_111 : treeBlockF 3552 3584 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_112 : treeBlockF 3584 3616 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_113 : treeBlockF 3616 3648 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_114 : treeBlockF 3648 3680 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_115 : treeBlockF 3680 3712 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_116 : treeBlockF 3712 3744 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_117 : treeBlockF 3744 3776 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_118 : treeBlockF 3776 3808 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_119 : treeBlockF 3808 3840 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_120 : treeBlockF 3840 3872 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_121 : treeBlockF 3872 3904 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_122 : treeBlockF 3904 3936 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_123 : treeBlockF 3936 3968 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_124 : treeBlockF 3968 4000 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_125 : treeBlockF 4000 4032 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_126 : treeBlockF 4032 4064 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_127 : treeBlockF 4064 4096 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_128 : treeBlockF 4096 4128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_129 : treeBlockF 4128 4160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_130 : treeBlockF 4160 4192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_131 : treeBlockF 4192 4224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_132 : treeBlockF 4224 4256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_133 : treeBlockF 4256 4288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_134 : treeBlockF 4288 4320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_135 : treeBlockF 4320 4352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_136 : treeBlockF 4352 4384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_137 : treeBlockF 4384 4416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_138 : treeBlockF 4416 4448 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_139 : treeBlockF 4448 4480 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_140 : treeBlockF 4480 4512 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_141 : treeBlockF 4512 4544 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_142 : treeBlockF 4544 4576 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_143 : treeBlockF 4576 4608 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_144 : treeBlockF 4608 4640 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_145 : treeBlockF 4640 4672 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_146 : treeBlockF 4672 4704 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_147 : treeBlockF 4704 4736 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_148 : treeBlockF 4736 4768 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_149 : treeBlockF 4768 4800 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_150 : treeBlockF 4800 4832 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_151 : treeBlockF 4832 4864 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_152 : treeBlockF 4864 4896 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_153 : treeBlockF 4896 4928 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_154 : treeBlockF 4928 4960 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_155 : treeBlockF 4960 4992 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_156 : treeBlockF 4992 5024 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_157 : treeBlockF 5024 5056 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_158 : treeBlockF 5056 5088 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_159 : treeBlockF 5088 5120 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_160 : treeBlockF 5120 5152 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_161 : treeBlockF 5152 5184 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_162 : treeBlockF 5184 5216 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_163 : treeBlockF 5216 5248 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_164 : treeBlockF 5248 5280 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_165 : treeBlockF 5280 5312 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_166 : treeBlockF 5312 5344 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_167 : treeBlockF 5344 5376 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_168 : treeBlockF 5376 5408 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_169 : treeBlockF 5408 5440 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_170 : treeBlockF 5440 5472 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_171 : treeBlockF 5472 5504 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_172 : treeBlockF 5504 5536 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_173 : treeBlockF 5536 5568 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_174 : treeBlockF 5568 5600 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_175 : treeBlockF 5600 5632 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_176 : treeBlockF 5632 5664 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_177 : treeBlockF 5664 5696 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_178 : treeBlockF 5696 5728 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_179 : treeBlockF 5728 5741 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
theorem nj_3_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_3_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_3_1 h1 h2)
theorem nj_3_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_1 (fun _ h1 h2 => treeBlockF_at nb_3_2 h1 h2)
theorem nj_3_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_2 (fun _ h1 h2 => treeBlockF_at nb_3_3 h1 h2)
theorem nj_3_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_3 (fun _ h1 h2 => treeBlockF_at nb_3_4 h1 h2)
theorem nj_3_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_4 (fun _ h1 h2 => treeBlockF_at nb_3_5 h1 h2)
theorem nj_3_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_5 (fun _ h1 h2 => treeBlockF_at nb_3_6 h1 h2)
theorem nj_3_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_6 (fun _ h1 h2 => treeBlockF_at nb_3_7 h1 h2)
theorem nj_3_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_7 (fun _ h1 h2 => treeBlockF_at nb_3_8 h1 h2)
theorem nj_3_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_8 (fun _ h1 h2 => treeBlockF_at nb_3_9 h1 h2)
theorem nj_3_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_9 (fun _ h1 h2 => treeBlockF_at nb_3_10 h1 h2)
theorem nj_3_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_10 (fun _ h1 h2 => treeBlockF_at nb_3_11 h1 h2)
theorem nj_3_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_11 (fun _ h1 h2 => treeBlockF_at nb_3_12 h1 h2)
theorem nj_3_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_12 (fun _ h1 h2 => treeBlockF_at nb_3_13 h1 h2)
theorem nj_3_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_13 (fun _ h1 h2 => treeBlockF_at nb_3_14 h1 h2)
theorem nj_3_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_14 (fun _ h1 h2 => treeBlockF_at nb_3_15 h1 h2)
theorem nj_3_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_15 (fun _ h1 h2 => treeBlockF_at nb_3_16 h1 h2)
theorem nj_3_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_16 (fun _ h1 h2 => treeBlockF_at nb_3_17 h1 h2)
theorem nj_3_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_17 (fun _ h1 h2 => treeBlockF_at nb_3_18 h1 h2)
theorem nj_3_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_18 (fun _ h1 h2 => treeBlockF_at nb_3_19 h1 h2)
theorem nj_3_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_19 (fun _ h1 h2 => treeBlockF_at nb_3_20 h1 h2)
theorem nj_3_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_20 (fun _ h1 h2 => treeBlockF_at nb_3_21 h1 h2)
theorem nj_3_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_21 (fun _ h1 h2 => treeBlockF_at nb_3_22 h1 h2)
theorem nj_3_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_22 (fun _ h1 h2 => treeBlockF_at nb_3_23 h1 h2)
theorem nj_3_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_23 (fun _ h1 h2 => treeBlockF_at nb_3_24 h1 h2)
theorem nj_3_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_24 (fun _ h1 h2 => treeBlockF_at nb_3_25 h1 h2)
theorem nj_3_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_25 (fun _ h1 h2 => treeBlockF_at nb_3_26 h1 h2)
theorem nj_3_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_26 (fun _ h1 h2 => treeBlockF_at nb_3_27 h1 h2)
theorem nj_3_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_27 (fun _ h1 h2 => treeBlockF_at nb_3_28 h1 h2)
theorem nj_3_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_28 (fun _ h1 h2 => treeBlockF_at nb_3_29 h1 h2)
theorem nj_3_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_29 (fun _ h1 h2 => treeBlockF_at nb_3_30 h1 h2)
theorem nj_3_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_30 (fun _ h1 h2 => treeBlockF_at nb_3_31 h1 h2)
theorem nj_3_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_31 (fun _ h1 h2 => treeBlockF_at nb_3_32 h1 h2)
theorem nj_3_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_32 (fun _ h1 h2 => treeBlockF_at nb_3_33 h1 h2)
theorem nj_3_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_33 (fun _ h1 h2 => treeBlockF_at nb_3_34 h1 h2)
theorem nj_3_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_34 (fun _ h1 h2 => treeBlockF_at nb_3_35 h1 h2)
theorem nj_3_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_35 (fun _ h1 h2 => treeBlockF_at nb_3_36 h1 h2)
theorem nj_3_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_36 (fun _ h1 h2 => treeBlockF_at nb_3_37 h1 h2)
theorem nj_3_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_37 (fun _ h1 h2 => treeBlockF_at nb_3_38 h1 h2)
theorem nj_3_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_38 (fun _ h1 h2 => treeBlockF_at nb_3_39 h1 h2)
theorem nj_3_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_39 (fun _ h1 h2 => treeBlockF_at nb_3_40 h1 h2)
theorem nj_3_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_40 (fun _ h1 h2 => treeBlockF_at nb_3_41 h1 h2)
theorem nj_3_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_41 (fun _ h1 h2 => treeBlockF_at nb_3_42 h1 h2)
theorem nj_3_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_42 (fun _ h1 h2 => treeBlockF_at nb_3_43 h1 h2)
theorem nj_3_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_43 (fun _ h1 h2 => treeBlockF_at nb_3_44 h1 h2)
theorem nj_3_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_44 (fun _ h1 h2 => treeBlockF_at nb_3_45 h1 h2)
theorem nj_3_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_45 (fun _ h1 h2 => treeBlockF_at nb_3_46 h1 h2)
theorem nj_3_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_46 (fun _ h1 h2 => treeBlockF_at nb_3_47 h1 h2)
theorem nj_3_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_47 (fun _ h1 h2 => treeBlockF_at nb_3_48 h1 h2)
theorem nj_3_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_48 (fun _ h1 h2 => treeBlockF_at nb_3_49 h1 h2)
theorem nj_3_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_49 (fun _ h1 h2 => treeBlockF_at nb_3_50 h1 h2)
theorem nj_3_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_50 (fun _ h1 h2 => treeBlockF_at nb_3_51 h1 h2)
theorem nj_3_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_51 (fun _ h1 h2 => treeBlockF_at nb_3_52 h1 h2)
theorem nj_3_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_52 (fun _ h1 h2 => treeBlockF_at nb_3_53 h1 h2)
theorem nj_3_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_53 (fun _ h1 h2 => treeBlockF_at nb_3_54 h1 h2)
theorem nj_3_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_54 (fun _ h1 h2 => treeBlockF_at nb_3_55 h1 h2)
theorem nj_3_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_55 (fun _ h1 h2 => treeBlockF_at nb_3_56 h1 h2)
theorem nj_3_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_56 (fun _ h1 h2 => treeBlockF_at nb_3_57 h1 h2)
theorem nj_3_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_57 (fun _ h1 h2 => treeBlockF_at nb_3_58 h1 h2)
theorem nj_3_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_58 (fun _ h1 h2 => treeBlockF_at nb_3_59 h1 h2)
theorem nj_3_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_59 (fun _ h1 h2 => treeBlockF_at nb_3_60 h1 h2)
theorem nj_3_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_60 (fun _ h1 h2 => treeBlockF_at nb_3_61 h1 h2)
theorem nj_3_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_61 (fun _ h1 h2 => treeBlockF_at nb_3_62 h1 h2)
theorem nj_3_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_62 (fun _ h1 h2 => treeBlockF_at nb_3_63 h1 h2)
theorem nj_3_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_63 (fun _ h1 h2 => treeBlockF_at nb_3_64 h1 h2)
theorem nj_3_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_64 (fun _ h1 h2 => treeBlockF_at nb_3_65 h1 h2)
theorem nj_3_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_65 (fun _ h1 h2 => treeBlockF_at nb_3_66 h1 h2)
theorem nj_3_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_66 (fun _ h1 h2 => treeBlockF_at nb_3_67 h1 h2)
theorem nj_3_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_67 (fun _ h1 h2 => treeBlockF_at nb_3_68 h1 h2)
theorem nj_3_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_68 (fun _ h1 h2 => treeBlockF_at nb_3_69 h1 h2)
theorem nj_3_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_69 (fun _ h1 h2 => treeBlockF_at nb_3_70 h1 h2)
theorem nj_3_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_70 (fun _ h1 h2 => treeBlockF_at nb_3_71 h1 h2)
theorem nj_3_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_71 (fun _ h1 h2 => treeBlockF_at nb_3_72 h1 h2)
theorem nj_3_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_72 (fun _ h1 h2 => treeBlockF_at nb_3_73 h1 h2)
theorem nj_3_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_73 (fun _ h1 h2 => treeBlockF_at nb_3_74 h1 h2)
theorem nj_3_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_74 (fun _ h1 h2 => treeBlockF_at nb_3_75 h1 h2)
theorem nj_3_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_75 (fun _ h1 h2 => treeBlockF_at nb_3_76 h1 h2)
theorem nj_3_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_76 (fun _ h1 h2 => treeBlockF_at nb_3_77 h1 h2)
theorem nj_3_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_77 (fun _ h1 h2 => treeBlockF_at nb_3_78 h1 h2)
theorem nj_3_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_78 (fun _ h1 h2 => treeBlockF_at nb_3_79 h1 h2)
theorem nj_3_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_79 (fun _ h1 h2 => treeBlockF_at nb_3_80 h1 h2)
theorem nj_3_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_80 (fun _ h1 h2 => treeBlockF_at nb_3_81 h1 h2)
theorem nj_3_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_81 (fun _ h1 h2 => treeBlockF_at nb_3_82 h1 h2)
theorem nj_3_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_82 (fun _ h1 h2 => treeBlockF_at nb_3_83 h1 h2)
theorem nj_3_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_83 (fun _ h1 h2 => treeBlockF_at nb_3_84 h1 h2)
theorem nj_3_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_84 (fun _ h1 h2 => treeBlockF_at nb_3_85 h1 h2)
theorem nj_3_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_85 (fun _ h1 h2 => treeBlockF_at nb_3_86 h1 h2)
theorem nj_3_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_86 (fun _ h1 h2 => treeBlockF_at nb_3_87 h1 h2)
theorem nj_3_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_87 (fun _ h1 h2 => treeBlockF_at nb_3_88 h1 h2)
theorem nj_3_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_88 (fun _ h1 h2 => treeBlockF_at nb_3_89 h1 h2)
theorem nj_3_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_89 (fun _ h1 h2 => treeBlockF_at nb_3_90 h1 h2)
theorem nj_3_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_90 (fun _ h1 h2 => treeBlockF_at nb_3_91 h1 h2)
theorem nj_3_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_91 (fun _ h1 h2 => treeBlockF_at nb_3_92 h1 h2)
theorem nj_3_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_92 (fun _ h1 h2 => treeBlockF_at nb_3_93 h1 h2)
theorem nj_3_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_93 (fun _ h1 h2 => treeBlockF_at nb_3_94 h1 h2)
theorem nj_3_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_94 (fun _ h1 h2 => treeBlockF_at nb_3_95 h1 h2)
theorem nj_3_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_95 (fun _ h1 h2 => treeBlockF_at nb_3_96 h1 h2)
theorem nj_3_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_96 (fun _ h1 h2 => treeBlockF_at nb_3_97 h1 h2)
theorem nj_3_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_97 (fun _ h1 h2 => treeBlockF_at nb_3_98 h1 h2)
theorem nj_3_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_98 (fun _ h1 h2 => treeBlockF_at nb_3_99 h1 h2)
theorem nj_3_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_99 (fun _ h1 h2 => treeBlockF_at nb_3_100 h1 h2)
theorem nj_3_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_100 (fun _ h1 h2 => treeBlockF_at nb_3_101 h1 h2)
theorem nj_3_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_101 (fun _ h1 h2 => treeBlockF_at nb_3_102 h1 h2)
theorem nj_3_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_102 (fun _ h1 h2 => treeBlockF_at nb_3_103 h1 h2)
theorem nj_3_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_103 (fun _ h1 h2 => treeBlockF_at nb_3_104 h1 h2)
theorem nj_3_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_104 (fun _ h1 h2 => treeBlockF_at nb_3_105 h1 h2)
theorem nj_3_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_105 (fun _ h1 h2 => treeBlockF_at nb_3_106 h1 h2)
theorem nj_3_107 : ∀ i, 0 ≤ i → i < 3456 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_106 (fun _ h1 h2 => treeBlockF_at nb_3_107 h1 h2)
theorem nj_3_108 : ∀ i, 0 ≤ i → i < 3488 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_107 (fun _ h1 h2 => treeBlockF_at nb_3_108 h1 h2)
theorem nj_3_109 : ∀ i, 0 ≤ i → i < 3520 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_108 (fun _ h1 h2 => treeBlockF_at nb_3_109 h1 h2)
theorem nj_3_110 : ∀ i, 0 ≤ i → i < 3552 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_109 (fun _ h1 h2 => treeBlockF_at nb_3_110 h1 h2)
theorem nj_3_111 : ∀ i, 0 ≤ i → i < 3584 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_110 (fun _ h1 h2 => treeBlockF_at nb_3_111 h1 h2)
theorem nj_3_112 : ∀ i, 0 ≤ i → i < 3616 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_111 (fun _ h1 h2 => treeBlockF_at nb_3_112 h1 h2)
theorem nj_3_113 : ∀ i, 0 ≤ i → i < 3648 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_112 (fun _ h1 h2 => treeBlockF_at nb_3_113 h1 h2)
theorem nj_3_114 : ∀ i, 0 ≤ i → i < 3680 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_113 (fun _ h1 h2 => treeBlockF_at nb_3_114 h1 h2)
theorem nj_3_115 : ∀ i, 0 ≤ i → i < 3712 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_114 (fun _ h1 h2 => treeBlockF_at nb_3_115 h1 h2)
theorem nj_3_116 : ∀ i, 0 ≤ i → i < 3744 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_115 (fun _ h1 h2 => treeBlockF_at nb_3_116 h1 h2)
theorem nj_3_117 : ∀ i, 0 ≤ i → i < 3776 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_116 (fun _ h1 h2 => treeBlockF_at nb_3_117 h1 h2)
theorem nj_3_118 : ∀ i, 0 ≤ i → i < 3808 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_117 (fun _ h1 h2 => treeBlockF_at nb_3_118 h1 h2)
theorem nj_3_119 : ∀ i, 0 ≤ i → i < 3840 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_118 (fun _ h1 h2 => treeBlockF_at nb_3_119 h1 h2)
theorem nj_3_120 : ∀ i, 0 ≤ i → i < 3872 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_119 (fun _ h1 h2 => treeBlockF_at nb_3_120 h1 h2)
theorem nj_3_121 : ∀ i, 0 ≤ i → i < 3904 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_120 (fun _ h1 h2 => treeBlockF_at nb_3_121 h1 h2)
theorem nj_3_122 : ∀ i, 0 ≤ i → i < 3936 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_121 (fun _ h1 h2 => treeBlockF_at nb_3_122 h1 h2)
theorem nj_3_123 : ∀ i, 0 ≤ i → i < 3968 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_122 (fun _ h1 h2 => treeBlockF_at nb_3_123 h1 h2)
theorem nj_3_124 : ∀ i, 0 ≤ i → i < 4000 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_123 (fun _ h1 h2 => treeBlockF_at nb_3_124 h1 h2)
theorem nj_3_125 : ∀ i, 0 ≤ i → i < 4032 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_124 (fun _ h1 h2 => treeBlockF_at nb_3_125 h1 h2)
theorem nj_3_126 : ∀ i, 0 ≤ i → i < 4064 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_125 (fun _ h1 h2 => treeBlockF_at nb_3_126 h1 h2)
theorem nj_3_127 : ∀ i, 0 ≤ i → i < 4096 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_126 (fun _ h1 h2 => treeBlockF_at nb_3_127 h1 h2)
theorem nj_3_128 : ∀ i, 0 ≤ i → i < 4128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_127 (fun _ h1 h2 => treeBlockF_at nb_3_128 h1 h2)
theorem nj_3_129 : ∀ i, 0 ≤ i → i < 4160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_128 (fun _ h1 h2 => treeBlockF_at nb_3_129 h1 h2)
theorem nj_3_130 : ∀ i, 0 ≤ i → i < 4192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_129 (fun _ h1 h2 => treeBlockF_at nb_3_130 h1 h2)
theorem nj_3_131 : ∀ i, 0 ≤ i → i < 4224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_130 (fun _ h1 h2 => treeBlockF_at nb_3_131 h1 h2)
theorem nj_3_132 : ∀ i, 0 ≤ i → i < 4256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_131 (fun _ h1 h2 => treeBlockF_at nb_3_132 h1 h2)
theorem nj_3_133 : ∀ i, 0 ≤ i → i < 4288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_132 (fun _ h1 h2 => treeBlockF_at nb_3_133 h1 h2)
theorem nj_3_134 : ∀ i, 0 ≤ i → i < 4320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_133 (fun _ h1 h2 => treeBlockF_at nb_3_134 h1 h2)
theorem nj_3_135 : ∀ i, 0 ≤ i → i < 4352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_134 (fun _ h1 h2 => treeBlockF_at nb_3_135 h1 h2)
theorem nj_3_136 : ∀ i, 0 ≤ i → i < 4384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_135 (fun _ h1 h2 => treeBlockF_at nb_3_136 h1 h2)
theorem nj_3_137 : ∀ i, 0 ≤ i → i < 4416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_136 (fun _ h1 h2 => treeBlockF_at nb_3_137 h1 h2)
theorem nj_3_138 : ∀ i, 0 ≤ i → i < 4448 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_137 (fun _ h1 h2 => treeBlockF_at nb_3_138 h1 h2)
theorem nj_3_139 : ∀ i, 0 ≤ i → i < 4480 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_138 (fun _ h1 h2 => treeBlockF_at nb_3_139 h1 h2)
theorem nj_3_140 : ∀ i, 0 ≤ i → i < 4512 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_139 (fun _ h1 h2 => treeBlockF_at nb_3_140 h1 h2)
theorem nj_3_141 : ∀ i, 0 ≤ i → i < 4544 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_140 (fun _ h1 h2 => treeBlockF_at nb_3_141 h1 h2)
theorem nj_3_142 : ∀ i, 0 ≤ i → i < 4576 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_141 (fun _ h1 h2 => treeBlockF_at nb_3_142 h1 h2)
theorem nj_3_143 : ∀ i, 0 ≤ i → i < 4608 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_142 (fun _ h1 h2 => treeBlockF_at nb_3_143 h1 h2)
theorem nj_3_144 : ∀ i, 0 ≤ i → i < 4640 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_143 (fun _ h1 h2 => treeBlockF_at nb_3_144 h1 h2)
theorem nj_3_145 : ∀ i, 0 ≤ i → i < 4672 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_144 (fun _ h1 h2 => treeBlockF_at nb_3_145 h1 h2)
theorem nj_3_146 : ∀ i, 0 ≤ i → i < 4704 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_145 (fun _ h1 h2 => treeBlockF_at nb_3_146 h1 h2)
theorem nj_3_147 : ∀ i, 0 ≤ i → i < 4736 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_146 (fun _ h1 h2 => treeBlockF_at nb_3_147 h1 h2)
theorem nj_3_148 : ∀ i, 0 ≤ i → i < 4768 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_147 (fun _ h1 h2 => treeBlockF_at nb_3_148 h1 h2)
theorem nj_3_149 : ∀ i, 0 ≤ i → i < 4800 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_148 (fun _ h1 h2 => treeBlockF_at nb_3_149 h1 h2)
theorem nj_3_150 : ∀ i, 0 ≤ i → i < 4832 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_149 (fun _ h1 h2 => treeBlockF_at nb_3_150 h1 h2)
theorem nj_3_151 : ∀ i, 0 ≤ i → i < 4864 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_150 (fun _ h1 h2 => treeBlockF_at nb_3_151 h1 h2)
theorem nj_3_152 : ∀ i, 0 ≤ i → i < 4896 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_151 (fun _ h1 h2 => treeBlockF_at nb_3_152 h1 h2)
theorem nj_3_153 : ∀ i, 0 ≤ i → i < 4928 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_152 (fun _ h1 h2 => treeBlockF_at nb_3_153 h1 h2)
theorem nj_3_154 : ∀ i, 0 ≤ i → i < 4960 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_153 (fun _ h1 h2 => treeBlockF_at nb_3_154 h1 h2)
theorem nj_3_155 : ∀ i, 0 ≤ i → i < 4992 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_154 (fun _ h1 h2 => treeBlockF_at nb_3_155 h1 h2)
theorem nj_3_156 : ∀ i, 0 ≤ i → i < 5024 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_155 (fun _ h1 h2 => treeBlockF_at nb_3_156 h1 h2)
theorem nj_3_157 : ∀ i, 0 ≤ i → i < 5056 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_156 (fun _ h1 h2 => treeBlockF_at nb_3_157 h1 h2)
theorem nj_3_158 : ∀ i, 0 ≤ i → i < 5088 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_157 (fun _ h1 h2 => treeBlockF_at nb_3_158 h1 h2)
theorem nj_3_159 : ∀ i, 0 ≤ i → i < 5120 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_158 (fun _ h1 h2 => treeBlockF_at nb_3_159 h1 h2)
theorem nj_3_160 : ∀ i, 0 ≤ i → i < 5152 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_159 (fun _ h1 h2 => treeBlockF_at nb_3_160 h1 h2)
theorem nj_3_161 : ∀ i, 0 ≤ i → i < 5184 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_160 (fun _ h1 h2 => treeBlockF_at nb_3_161 h1 h2)
theorem nj_3_162 : ∀ i, 0 ≤ i → i < 5216 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_161 (fun _ h1 h2 => treeBlockF_at nb_3_162 h1 h2)
theorem nj_3_163 : ∀ i, 0 ≤ i → i < 5248 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_162 (fun _ h1 h2 => treeBlockF_at nb_3_163 h1 h2)
theorem nj_3_164 : ∀ i, 0 ≤ i → i < 5280 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_163 (fun _ h1 h2 => treeBlockF_at nb_3_164 h1 h2)
theorem nj_3_165 : ∀ i, 0 ≤ i → i < 5312 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_164 (fun _ h1 h2 => treeBlockF_at nb_3_165 h1 h2)
theorem nj_3_166 : ∀ i, 0 ≤ i → i < 5344 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_165 (fun _ h1 h2 => treeBlockF_at nb_3_166 h1 h2)
theorem nj_3_167 : ∀ i, 0 ≤ i → i < 5376 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_166 (fun _ h1 h2 => treeBlockF_at nb_3_167 h1 h2)
theorem nj_3_168 : ∀ i, 0 ≤ i → i < 5408 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_167 (fun _ h1 h2 => treeBlockF_at nb_3_168 h1 h2)
theorem nj_3_169 : ∀ i, 0 ≤ i → i < 5440 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_168 (fun _ h1 h2 => treeBlockF_at nb_3_169 h1 h2)
theorem nj_3_170 : ∀ i, 0 ≤ i → i < 5472 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_169 (fun _ h1 h2 => treeBlockF_at nb_3_170 h1 h2)
theorem nj_3_171 : ∀ i, 0 ≤ i → i < 5504 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_170 (fun _ h1 h2 => treeBlockF_at nb_3_171 h1 h2)
theorem nj_3_172 : ∀ i, 0 ≤ i → i < 5536 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_171 (fun _ h1 h2 => treeBlockF_at nb_3_172 h1 h2)
theorem nj_3_173 : ∀ i, 0 ≤ i → i < 5568 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_172 (fun _ h1 h2 => treeBlockF_at nb_3_173 h1 h2)
theorem nj_3_174 : ∀ i, 0 ≤ i → i < 5600 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_173 (fun _ h1 h2 => treeBlockF_at nb_3_174 h1 h2)
theorem nj_3_175 : ∀ i, 0 ≤ i → i < 5632 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_174 (fun _ h1 h2 => treeBlockF_at nb_3_175 h1 h2)
theorem nj_3_176 : ∀ i, 0 ≤ i → i < 5664 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_175 (fun _ h1 h2 => treeBlockF_at nb_3_176 h1 h2)
theorem nj_3_177 : ∀ i, 0 ≤ i → i < 5696 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_176 (fun _ h1 h2 => treeBlockF_at nb_3_177 h1 h2)
theorem nj_3_178 : ∀ i, 0 ≤ i → i < 5728 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_177 (fun _ h1 h2 => treeBlockF_at nb_3_178 h1 h2)
theorem nj_3_179 : ∀ i, 0 ≤ i → i < 5741 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_178 (fun _ h1 h2 => treeBlockF_at nb_3_179 h1 h2)
theorem nc_3 : ∀ i, 0 ≤ i → i < 5741 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5741 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := nj_3_179
theorem lb_3 : LowerBin m_3 s_3 g_3 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def g_4 : Nat := 0x15151577155517ff
def ep_4 : Nat := 0x40028800000062000002aa00000062004000e8040404000400060010101022100012001515154415551400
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

def wg : List Gate := [⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [14, 12]⟩]
theorem wfits : Monotone2 ⟨wg, 15⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3937069056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941264008 * 2 ^ 32 + 3937069056)) (10 - 1) := by
  rw [show canon fullMask (3941264008 * 2 ^ 32 + 3937069056) = g_4 by decide]
  exact lb_4

end PEqualNP.Outside.L_meta_123187

theorem PEqualNP.Outside.L_meta_123187 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3937069056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3937069056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123187.table2_from_lowerBin (3941264008 * 2 ^ 32 + 3937069056) 10 PEqualNP.Outside.L_meta_123187.root_lb PEqualNP.Outside.L_meta_123187.wg 15 rfl PEqualNP.Outside.L_meta_123187.wfits PEqualNP.Outside.L_meta_123187.weval
