import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93003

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

def m_0 : Nat := 0x5500000055000000
def s_0 : List Nat := [0x1100000011000000, 0x500000005000000, 0x55000000]
def g_0 : Nat := 0x100000015000000
def ep_0 : Nat := 0x1400000000000000000000000000000000000000010000000400000001000000100000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x5500000055000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x5500000055000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x3300000033000000
def s_1 : List Nat := [0x1100000011000000, 0x300000003000000, 0x33000000]
def g_1 : Nat := 0x100000013000000
def ep_1 : Nat := 0x1200000000000000000000000000000000000000010000000200000000000000000000000100000010000000
theorem epk_1 : ep_1 = edgePack 0x3300000033000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x3300000033000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf0000000f0
def s_2 : List Nat := [0x5000000050, 0x3000000030, 0xf0]
def g_2 : Nat := 0x1000000070
def ep_2 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040
theorem epk_2 : ep_2 = edgePack 0xf0000000f0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf0000000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf0000000f000000
def s_3 : List Nat := [0x500000005000000, 0x300000003000000, 0xf000000]
def g_3 : Nat := 0x100000007000000
def ep_3 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000000
theorem epk_3 : ep_3 = edgePack 0xf0000000f000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf0000000f000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x5500550000000000
def s_4 : List Nat := [0x1100110000000000, 0x500050000000000, 0x550000000000]
def g_4 : Nat := 0x100150000000000
def ep_4 : Nat := 0x1400000000000000000000000000010004000000000001001000000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x5500550000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0x5500550000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x3300330000000000
def s_5 : List Nat := [0x1100110000000000, 0x300030000000000, 0x330000000000]
def g_5 : Nat := 0x100130000000000
def ep_5 : Nat := 0x1200000000000000000000000000010002000000000000000000000000000100100000000000
theorem epk_5 : ep_5 = edgePack 0x3300330000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x3300330000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf000f0
def s_6 : List Nat := [0x500050, 0x300030, 0xf0]
def g_6 : Nat := 0x100070
def ep_6 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_6 : ep_6 = edgePack 0xf000f0 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf000f0000000000
def s_7 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_7 : Nat := 0x100070000000000
def ep_7 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_7 : ep_7 = edgePack 0xf000f0000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0x5555000000000000
def s_8 : List Nat := [0x1111000000000000, 0x505000000000000, 0x55000000000000]
def g_8 : Nat := 0x115000000000000
def ep_8 : Nat := 0x14000000000000010400000000000001100000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x5555000000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0x5555000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0x3333000000000000
def s_9 : List Nat := [0x1111000000000000, 0x303000000000000, 0x33000000000000]
def g_9 : Nat := 0x113000000000000
def ep_9 : Nat := 0x12000000000000010200000000000000000000000000000110000000000000
theorem epk_9 : ep_9 = edgePack 0x3333000000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0x3333000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xf0f0
def s_10 : List Nat := [0x5050, 0x3030, 0xf0]
def g_10 : Nat := 0x1070
def ep_10 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_10 : ep_10 = edgePack 0xf0f0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0xf0f000000000000
def s_11 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_11 : Nat := 0x107000000000000
def ep_11 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_11 : ep_11 = edgePack 0xf0f000000000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0xff00
def s_12 : List Nat := [0x5500, 0x3300, 0xf00]
def g_12 : Nat := 0x1700
def ep_12 : Nat := 0x60000000000000012000000000000001400
theorem epk_12 : ep_12 = edgePack 0xff00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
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

def m_13 : Nat := 0xff0000
def s_13 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_13 : Nat := 0x170000
def ep_13 : Nat := 0x6000000000000001200000000000000140000
theorem epk_13 : ep_13 = edgePack 0xff0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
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

def m_14 : Nat := 0xff000000
def s_14 : List Nat := [0x55000000, 0x33000000, 0xf000000]
def g_14 : Nat := 0x17000000
def ep_14 : Nat := 0x600000000000000120000000000000014000000
theorem epk_14 : ep_14 = edgePack 0xff000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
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

def m_15 : Nat := 0xff00000000
def s_15 : List Nat := [0x5500000000, 0x3300000000, 0xf00000000]
def g_15 : Nat := 0x1700000000
def ep_15 : Nat := 0x60000000000000012000000000000001400000000
theorem epk_15 : ep_15 = edgePack 0xff00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_15 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 1 bds_15 (dagTraceF m_15 s_15 3 f_15) (cur_15 0) s_15 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15 : treeBlockF 0 1 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15) = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15) i = true := fun _ h1 h2 => treeBlockF_at nb_15 h1 h2
theorem lb_15 : LowerBin m_15 s_15 g_15 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff0000000000
def s_16 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_16 : Nat := 0x170000000000
def ep_16 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_16 : ep_16 = edgePack 0xff0000000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_16] at hb
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_16 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 1 bds_16 (dagTraceF m_16 s_16 3 f_16) (cur_16 0) s_16 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16 : treeBlockF 0 1 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 1 (dagTraceF m_16 s_16 3 f_16) cur_16) = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 1 (dagTraceF m_16 s_16 3 f_16) cur_16) i = true := fun _ h1 h2 => treeBlockF_at nb_16 h1 h2
theorem lb_16 : LowerBin m_16 s_16 g_16 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000000000
def s_17 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_17 : Nat := 0x17000000000000
def ep_17 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_17 : ep_17 = edgePack 0xff000000000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_17] at hb
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_17 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 1 bds_17 (dagTraceF m_17 s_17 3 f_17) (cur_17 0) s_17 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17 : treeBlockF 0 1 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1 (dagTraceF m_17 s_17 3 f_17) cur_17) = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1 (dagTraceF m_17 s_17 3 f_17) cur_17) i = true := fun _ h1 h2 => treeBlockF_at nb_17 h1 h2
theorem lb_17 : LowerBin m_17 s_17 g_17 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x2222222222222222
def s_18 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_18 : Nat := 0x2020202020222
def ep_18 : Nat := 0x200002000000200000000200002000000000020000202020202020000000000000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0x2222222222222222 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_18_2 (Nat.sub p 64)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 64 bds_18 (dagTraceF m_18 s_18 5 f_18) (cur_18 0) s_18 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) i = true := nj_18_1
theorem lb_18 : LowerBin m_18 s_18 g_18 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0x4444444444444444
def s_19 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_19 : Nat := 0x4040404040444
def ep_19 : Nat := 0x400004000000400000000400004000000000040000404040404040000000000000000000000000000000000
theorem epk_19 : ep_19 = edgePack 0x4444444444444444 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_19_2 (Nat.sub p 64)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 64 bds_19 (dagTraceF m_19 s_19 5 f_19) (cur_19 0) s_19 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) i = true := nj_19_1
theorem lb_19 : LowerBin m_19 s_19 g_19 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x5050505050505050
def s_20 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_20 : Nat := 0x10101010101050
def ep_20 : Nat := 0x1000004000001000000000400010000000000040000000000000000000101010101010000000000000000000
theorem epk_20 : ep_20 = edgePack 0x5050505050505050 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0x5050505050505050 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_20_2 (Nat.sub p 64)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 64 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := nj_20_1
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0x3030303030303030
def s_21 : List Nat := [0x1010101010101010, 0x30003000300030, 0x303000003030, 0x30303030]
def g_21 : Nat := 0x10101010101030
def ep_21 : Nat := 0x1000002000001000000000200010000000000020000000000000000000000000000000000010101010101000
theorem epk_21 : ep_21 = edgePack 0x3030303030303030 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0x3030303030303030 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_21_2 (Nat.sub p 64)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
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

def m_22 : Nat := 0x5500550055005500
def s_22 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_22 : Nat := 0x100150015001500
def ep_22 : Nat := 0x1400000000001400000000000000000000000000010004000400040001001000100010000000000000000000
theorem epk_22 : ep_22 = edgePack 0x5500550055005500 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_22 : ∀ b ∈ bds_22, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0x3300330033003300
def s_23 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_23 : Nat := 0x100130013001300
def ep_23 : Nat := 0x1200000000001200000000000000000000000000010002000200020000000000000000000100100010001000
theorem epk_23 : ep_23 = edgePack 0x3300330033003300 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_23 : ∀ b ∈ bds_23, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf000f000f000f0
def s_24 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_24 : Nat := 0x10001000100070
def ep_24 : Nat := 0x6000000000000000600000000000000000000000000000000000100010001000200010001000100040
theorem epk_24 : ep_24 = edgePack 0xf000f000f000f0 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_24 : ∀ b ∈ bds_24, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x5555000055550000
def s_25 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_25 : Nat := 0x115000015150000
def ep_25 : Nat := 0x1400000000000000000000000014000000000000010400000404000001100000101000000000000000000000
theorem epk_25 : ep_25 = edgePack 0x5555000055550000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_25 : ∀ b ∈ bds_25, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x3333000033330000
def s_26 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_26 : Nat := 0x113000013130000
def ep_26 : Nat := 0x1200000000000000000000000012000000000000010200000202000000000000000000000110000010100000
theorem epk_26 : ep_26 = edgePack 0x3333000033330000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_26 : ∀ b ∈ bds_26, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f00000f0f0
def s_27 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_27 : Nat := 0x101000001070
def ep_27 : Nat := 0x6000000000000000000000000000000060000000000000000000001010000010200000101000001040
theorem epk_27 : ep_27 = edgePack 0xf0f00000f0f0 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff000000ff000000
def s_28 : List Nat := [0x5500000055000000, 0x3300000033000000, 0xf0000000f000000, 0xff000000]
def g_28 : Nat := 0x100000017000000
def ep_28 : Nat := 0x1600000000000000000000000000000000000000010000000600000001000000120000000100000014000000
theorem epk_28 : ep_28 = edgePack 0xff000000ff000000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_14, s_14, 4, g_14)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_3
  · exact lb_14
theorem sub_28 : ∀ b ∈ bds_28, 0xff000000ff000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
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

def m_29 : Nat := 0x5555555500000000
def s_29 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_29 : Nat := 0x115151500000000
def ep_29 : Nat := 0x1400000000000014000000000000010404040000000001101010000000000000000000000000
theorem epk_29 : ep_29 = edgePack 0x5555555500000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_29 : ∀ b ∈ bds_29, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0x3333333300000000
def s_30 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_30 : Nat := 0x113131300000000
def ep_30 : Nat := 0x1200000000000012000000000000010202020000000000000000000000000110101000000000
theorem epk_30 : ep_30 = edgePack 0x3333333300000000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_30 : ∀ b ∈ bds_30, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_31 : Nat := 0x10101070
def ep_31 : Nat := 0x600000000000000060000000000000000000000000101010200000000010101040
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f0 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 4 f_31) (cur_31 0) s_31 4 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 4 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ff0000000000
def s_32 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_32 : Nat := 0x100170000000000
def ep_32 : Nat := 0x1600000000000000000000000000010006000000000001001200000000000100140000000000
theorem epk_32 : ep_32 = edgePack 0xff00ff0000000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7), (m_16, s_16, 4, g_16)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_5
  · exact lb_7
  · exact lb_16
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_32_1 (Nat.sub p 32)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_33 : Nat := 0xffff000000000000
def s_33 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_33 : Nat := 0x117000000000000
def ep_33 : Nat := 0x16000000000000010600000000000001120000000000000114000000000000
theorem epk_33 : ep_33 = edgePack 0xffff000000000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9), (m_11, s_11, 4, g_11), (m_17, s_17, 4, g_17)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_11
  · exact lb_17
theorem sub_33 : ∀ b ∈ bds_33, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_33_1 (Nat.sub p 32)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 43 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 43 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 43 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 43 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 43 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 43 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := nj_33_1
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0x5555555555555555
def s_34 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_34 : Nat := 0x115151515151555
def ep_34 : Nat := 0x1400004000001400000000400014000000000040010404040404040001101010101010000000000000000000
theorem epk_34 : ep_34 = edgePack 0x5555555555555555 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 6, g_19), (m_20, s_20, 6, g_20), (m_22, s_22, 5, g_22), (m_25, s_25, 5, g_25), (m_29, s_29, 5, g_29), (m_8, s_8, 4, g_8), (m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_20
  · exact lb_22
  · exact lb_25
  · exact lb_29
  · exact lb_8
  · exact lb_0
  · exact lb_4
theorem sub_34 : ∀ b ∈ bds_34, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd881d782d701c6229b569b009a029a0099029900920e92008e87772f76817503750074816c905b235a815a80580556835680558255014d103ba314ce00a80001 0x7c8c02035007891003a4c09916825456006d6824356012d3801b4d00a92402a410165682215600653803949006508019410065000193e0164e4019320064c40592a0844980585a0741581c04e00e1240584200e104038400060e80183601e0b8058220120780481d00317c01c5b18915c00c53002d7c06b5b178d5c00b53006d3c06b4b168d1c01b4300297c00a5e01696c05a5a01695c5425600294c00a5200693c01a4e01692c05a4a01691c4a24600690c01a420168fc02a3e0168ec05a3a0168dc412360168cc02a3200257c0395b016568059570e85580095300653c0394b016528059470c8518019430164fc0793e00e4ec0593700e4cc059320124bc0492e0124b40085f01216c0585a01615c2705600214c0184f01212c0584a01611c1b04600610c0583f01a0f80483b0160dc048330160c80382f00e0b80382d00e07c0381e01206c0481900e04c038120120441101004c5701905404c570170540031401826c00e9801616c012580121240541b003868020190038600021700f05400613007044002d001315c016540038580141500d0440100d000b4f006d2c12347002d0c00a4f01a92c06a4700290c01a3f01a8ec06a370068cc0094f01652c0594700250c0193f0164ec059370064cc0592f0164ac0592a01649c0692601648c0084f00e12c0384a00e11c0c04600210c0183f00e0ec0383a00e0dc030360060cc0382f00a0b80382b00e09c0382300a0880381f0160780381d03805001c50006d000d01401610003b4e002d340e24d01491400a3d0348d40294900a5040093d01a4d405849002104058390020c40581a01a05803c5e0031741035d006d6408355006d4400b4d03cd1406a5d00a96406a5500a94400a4d01a9140095d00e56400955002544039490025040392a01a4980085d01216400855002144048490021040482a01a0980381d00e068038160120540c0140180500925c00a9400395001214005014002d4000b400100500294001610005840018d28053460069280424600e8f801a3d00a4e4029310064b4069250160e4018310160a401821016068068160031780a45a02115800c52006d680735600ed3801b4d01a93402a4901a91402a410068f406a35006534039490065140194100e4e40193100e4a80692600613404849006114018410120e4018310120a80682600e0740381a00e0580481500c05000c5f00716c1445700314c00b5f01ad6c06b57002d4c01b4f01ad2c06b47006d0c00a5f00e96c03a5700294c01a4f00e92c03a4700690c03a3f00e8ec03a3a00e8dc06a3600e8cc0095f01256c0495700254c0194f01252c0494700650c0493f0124ec0493a0124dc069360124cc0392f00e4b40392b00e4a80392700e498049250444900085f0021780385b00e1680385702c158008530021480184f0061380384b00e12803847008118018430061080383f00a0f80383b00e0e80383701a0d80383300a0c80382f00e0b80382d00e07c0481e00e07400b4f006d2f38347002d0c00a4fcd892f1924700290c01a3fc548eed42370068cc0094fb4852eaf14700250c0193faac4ee641370064ce4012f8704ade712773848c0084f73012d9f04700210c0183f66c0ed4a0370060cd2602f4080acc50272b008c8801f19006c1a01700404c0001f 16 65535 7 127 11 2047 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0668295165017289c416e0db026b05a4264158c141890013e08f413b08d853504d013400cc131083e20e042c3090820106080450004000 0xa30016a0f8910052800a40052a0121402c0804c5c078bc0317601aeb83550169afcd14152c82a51012bc1256404a900951012a0025382ca48094201282164e9e89b0592a7824cec178242c85852090a2121400425008460b074740d83417058220703c0e074241802a50092a012141b0a2290440346006d41b12201a40034600a50024200581009698e5169c22b01b5a6e6ac0ed380da682a490548216569a8ab0194e09292065080ca0819400327c164e40c99019310b254d04982c2d280566609c121242c210484109080060e80c1b0682e0b0440e0781c0e838405e268a40d0051800b505e48802940052002950070a0160401dae2a34454460acd41492204c5e018bac4d7529aa80b4d6068a0a96415288095e072b20254804a8809500129c1652404a1009410b274b84d82c952d126580bc0e1642c2903851070a00212804230583a5006c1e0b82c110481e0903a0e0c0152803950070a08c510f02201a30036a08c9100d2001a30052800e1002c081f344 14 16383 6 63 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x83360c08109fc27235c806e11b806d05b0158516005801600580150450114004f053813a50e803a00e023800e003608c452c140e90204002 0xc24d8169a2393205a60054790c8d300b6039600f2797c1b024300683c0d0201252024240394807091749702d2c442540b4a00a8f2111a5c15c072a01e4f2d82e048500d0781a0400e2801b406c2688c0d005ae00c5c0b8bc03176c9ae81b599e6aa06d4405a6d8345ae4ba0a966392a82a51ac2bc165742c9d35136aa0bc161742c1d22036a44b80a94288ae5005c016a002d01f0a22f0440149802d30062f5345a9e8ac031480dad4e3560b69c06d36692682a498848a0a9042cad3d1569829c165342c2d2e0569609c1613641ae01b508a8b003140052800a40072a012140340801a40034600e500242006810016bd24d6a39ab00b520369d18d2a21a301b420d4b50c9583525422460b47c168f42cad3c1560b294d05183c9f0593d0525c0e4a41491039210b24016169682b0584a4208c1a0f82c1e8282e090520a0882410858200703c120641c09048110d02012101f09a1e034 14 16383 6 63 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa202a20095999580940394009381849e84808401828382808201731e730071835bac590559005900540a5400530253004e0a36300bd50b010212020001020002 0x79044670248045a7f45601b5a7e35604b4e01b4d02a4902a4103949039410592a079260485a780567d04e0484d0183e018320482d0482a078260482566024058160481501c5001b40790347924404c5e00c5d7b35d01b597535501b5100b4d7a34507a5d02a5907a5502a510095d0095905955009510094d059450592a079260085d03859008550085104849008410483a780360481d048155115c00b5000b40730447324400c5e7645a7545600c5201b5a7435604b4e01b4d07a4d02a4907a4502a410194d0194905945019410193d059350592a079260485a720560184d03849018450184104839018310481d0481500b407015c0395000b4f01b4b6f34700b4300a4f02a4b02a4700a4301a3f02a3b02a3701a330094f0394b05947009430193f0393b05937019330292f0292b0292a0292702926029230084f0484b04847008430183f0483b04837018330282f0282b02827028230381f0481d0481b04817048150381300b4004858680546b0446703404b4e00b4d6c24d6824500a3d6b2350294906941038490384106940038406934a6834601a4a6724604a3e01a3d0293906931038390383100b4f01b4b6d34700b4300a4f07a4b07a4700a4301a3f07a3b07a3701a330094f0394b05947009430193f0393b05937019330592f0392b05927039230084f0484b0484a048476a046008430183f0483b0483a0483766036018330482f0682e0382b0482704823048220381f0381e0481b04817038130381200c5f01c5b8545700c5300b5f06b5b07b5700b5301b4f06b4b07b4701b4300a5f03a5b05a5700a5301a4f03a4b05a4701a4305a3f03a3b05a3a05a3707a3603a330095f0495b0495a0495781156009530194f0494b0494a049477c146019430493f0693e0493b0493704933049320392f0392e0492d049270492503923039220085f0085e0485b0485a048577705600853008520184f0184e0484b0484a048477104601843018420483f0283e0483d6e03c0483b0483a0483707836048356503404833028320482705826048250381f0381e0381d1301000c506326c05a684f26405a6000a5c5825401a4c4e24403968381643f15437144048682506430054240441201004958048580395803858 16 65535 7 127 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa303a300a281939e93809301918391809101821e820080836aac680568006800630a6300620262005d0a45301ad519821901109110010f020f00029902010004 0x1c5001b409d1349d24403c5e00c5d9f35d01b599935501b5100b4d9e34506a5d02a5906a5502a510095d03959009550095103949009410393a9c1360085d0085905855008510084d058450582a068260381a038165005c00b5000b40971449724400c5e9a45a9945600c5201b5a9835603b4e01b4d06a4d02a4906a4502a410395a961560194d03949019450194103939019310184d0184905845018410183d058350582a068260381a0381600b409405c0485000b4f01b4b9334700b4300a4f02a4b02a4700a4301a3f02a3b02a3701a330094f0394b03947009430193f0393b03937019330292f0292b02927029230084f0484b05847008430183f0483b05837018330282f0282b0282a0282702826028230381f0381b0381a03817038160381300b40039588c1548f1448b13403b4e00b4d9024d8c24500a3d8f2350294906941048490484106940048408d34a8c34601a4a8b24603a3e01a3d0293906931048390483100b4f01b4b9134700b4300a4f06a4b06a4700a4301a3f06a3b06a3701a330094f0394b0394a039478e146009430193f0393b0393a039378a136019330392f0692e0392b0392703923039220084f0484b05847008430183f0483b05837018330582f0482b05827048230381f0381b0481903817038130381100c5f01c5ba945700c5300b5f06b5b06b5700b5301b4f06b4b06b4701b4300a5f03a5b03a5a03a57a525600a5301a4f03a4b03a4a03a47a024601a4303a3f06a3e03a3b03a3703a3303a320095f0095e0395b0395a039579b15600953009520194f0194e0394b0394a039479514601943019420393f0293e0393d9213c0393b0393a0393706936039358913403933029320392f0392e0392d0085f0485b05857008530184f0484b05847018430583f0483b0583a0583706836048330382b0382a0482903827038260382303821038170381605815510547002c0385800c508726c03a60049687f164831547e1448606c0486875064048600085c7a0540184c740446f03c6d0346c024730346b02404c5e00c5d8435d7f35500b4d8334502a5902a5103959039510592a079268205e0485d0084e008420483a720360482d0482a07826048256a02405816048156902402a50039501705c68024 16 65535 7 127 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa580a2078aaf8a0188838880880180106ea36e016e006b856a036a006902688160904f23284e278126821e111d811c821c8010190f810d840c820c8000190000 0xb40be25c07a5002858b0054b8044af03400b4f01b4bbd34700b4300a4f07a4b07a4700a4301a3f07a3b07a3701a330094f0594b05947009430193f0593b05937019330592f0592d0592b0592705925059230084f0284b0284a02847b7046008430183f0283b0283a02837ae036018330282f0782e0282d0281f0381e0281b028170281302812b902401c5001b40b80240794002b4e00b4db924db024500a3db82350794900941079390093103849038410083d058350581d0581502c5e00c5dbb35d01b59b335501b5100b4dba34500a5d02a5900a5500a5102a4900a410595d0395905955039510094d059450292d059250085d04859008550085104849008410282d0282a0282604825b70240481a05816b102402a50b415c0395004850b002400b5000b40af024079400384007940b134ab034601a4aaf24602a3e01a3d0793901931079290192103839038310182d058250581d0581500c5eb545ab345600c5201b5ab235602b4e01b4d01a4d02a4901a4501a4102a3901a310594d0394905945039410193d059350292d059250184d04849018450184104839018310282d0282a0282604825ae0240481a0581600c5f01c5bbf45700c5300b5f02b5b02b5700b5301b4f02b4b02b4701b4300a5f05a5b05a5700a5301a4f05a4b05a4701a4302a3f02a3d02a3b02a3705a3502a330095f0495b04957009530194f0494b04947019430293f0293d0293b0293a029370293604935bc1340492f0492b0492a0492705926049230085f0085e0285b0285a02857b605600853008520184f0184e0284b0284a02847ad04601843018420283f0283e0283d0282f0382e0282b0282a028270582602823028220281f0481e0281d03958500549402c00c5003a68a3264a7254a2244ab16c0396899164039600095c9e1540194c981449313c91134aa06c0486090124971348f12403c5e00c5da835da335500b4da734502a5902a51a615e0395d0094e009420393a961360392d0392a06926039258e12404859048510582a0682603816058158d12402a501915c8c124048509d1448b124a445aa345601b5aa235603b4e01b4d02a4902a410395a9c156a114e0394d0193e019320392d0392a06926039258a12404849048410582a068260381605815 16 65535 7 127 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd601a80b481628dc403840b040df82be037a06f405e01ba05308a5c0ca03920522063c147018e011a062c1450168442558480080210001c08380000e 0x9470048380152400a521bc6b807b58221aa01ed41ba4b802a5001c9c0d04d00b250dc05c024280160800d038029406c11a34c4d00146000b506c12200ad71a8688d42306a9a834c910098bc00c5d6d1aeb3cd540169ad93450052f00a964014a400a51005280029380f49200a420052081e8e9ae46cd615e014ac81e548052a202950004a50025180f274d2136024970124b4070b20385103c168b40940b032058110149800a940052a003850669223245100346001b5066922328d1194460cb3506492200a931a08b4cf45600dad338d580969c01b4d03d2d3309580349c02a4900d210069040348001a3e03d1c8068c8034620795a640ab31c5380529207942014a080a5000327401936024970124b4070920384103c168840940b032058110062f80716e008ae00c53005af802d780f6b607b5a03dabbe8d58016a600b5200da7806d380f69607b4a03da3bc0d180368601b420052f80a96c0f4b407a577512b00294c0349e02a4b03d2501e91dc648c01a430251f8128f80947a0095f02cadb7c55c012a60194f02ca5b6c51c032860793f03c9e8164ec07272079372089a8164cc072620292f02c958164a40d24e0292302c9080217c090b60785a03c2bb44158010a60184f0242581e1280f08ec604600c2180a0fc0507c0283d0141780a0b809056048290141180a08809042bc02002c0f81a07809036058170240981a0497c2b8c40545f12e308150018a0c336c015b03045b0092c0bd1346003600a1a1660c8028600042e2e815003098b2044 15 32767 7 127 11 2047 21 2097151
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a1264199026018452100840210084020047c11ec17b01e816651941630988160097c13d88f01390cdc23604d02330446211003c20d0800d 0x1c5001b40e6234cd03400b5c00c5c07c5e00c5dff35d01b59f535501b5100b4dfe345fd25e07a5d07a3ae5236fc15d039594715503951fb05e0785d0783acc036f825cf715c03950f605c00b5000b40ed244d804400a4c00b4c00c5ef945af545600c5201b5af435607b4e01b4d07a5aec256f324e07a4df214d0394944145039410785ad7056f104e0784d04840ed234c903400a3000b50ed24404c5c02c5e00c5def35de835500b4dee34500a5e04a5900a5200a5100a5000a4e07a4900a4200a4107a3aec23603959039510792d43125eb05e048590785204851048500084a008460783ac80360282e0282d0681e068120483004a500395004850e6244d304401a3001b50e624404b4ce945ae845601b5ae735602b4e01b4d07a5ae525601a4e04a4901a4201a4101a4001a3e07a3901a3201a3103949039410792d421250785ad2056e404e048490784204841048400183a018360282e0282d0681e0681204a480484802a5802958e236c07b684736407b60e126c02a60039383c13405928e006c04860058200681c 14 16383 6 63 11 2047 20 1048575
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa301a104a002a00093999380920392009181829e82808201808380808001711e71006f8359ac570557005700520a5200510251004c0a343009d5090100120000 0x41c050054a0039506102e4180522e089050148f22d475158036b51c356025a7006d340549202a4101ca480e5040b25a059250242d45815a3609c0484d00c1f0060c80f04c048250240e8120680b02c048158200a00714003681170348b922013178018bb1935d00dacc4cd54036a200b4d8c1a2802974014b207a55005288029340f48a0595d01cac816554072a20592d02c92802174050b20085500428812124010820483a8b01b0120b40904af825c005a8002d0222089112440062f45116a268ac00c5200dad448d580969c01b4d00d268069240f48a01a4100d1e81e8d40b29a0394902ca280e5040b25a059250242d4401580309a0284900c22806104090720183102416812094016810e25c01528002d3c036970d347005a180293c0549606a47005218068fc0547606a3700d1980253c0729603947004a18064fc072760393700c9980a4bc0725a0392b01c9380e494052460084f0242581211c010860183f0241d8120dc030660282f024168120ac0904e048250141180e07c070360381701409802d00090b106054848224140d00969c00b4d85126c189140147b09235014a480a5040709205841014a00161020e6950634600d254149180947c01a3d0149c80a4c40707205831005a7806d2e1668e00b430052780a92c0f48e00a4300d1f80a8ec0f46e01a33004a781652c0b28e0094300c9f8164ec0b26e01933014978164ac0b24e029230042781212c09094048478402300210c0307e0483b0241d0120de0806c018330141780a0b809056048270141180a0880903e0581e0140d81205c09026048120062f80716e468ae00c53005af80ad6c0f6ae00b5300da780ad2c0f68e01b430052f81696c0b4ae00a5300d2781692c0b48e01a430151f8168f40b47605a3702d1a80a8cc012be0495b024ad01255e3e2ac0095300ca781252c09294049478d0a300650c0527e0293e0249e8124dc0926a02933014990124bc0b25c0492b0249381248c092440085f0042f01216c090b4048578a82b00214c010a40184f00c2701212c09094048478782300610c030840483703c1b0120d40905e0382e02416c300b0090560482a024138160980904b030240241180e0880503e0281e0140eaf8080018a10136c03db43d4d900f6c000b5c7f1aa006d31e868802a68741323b8951ce48804868678323641519c088bd020 16 65535 7 127 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa219a200a083a080a001911e910090818f038f008e817f9e7f807e03682c658565806580608a60805f825f805a8a42b01855170216810e110d810c820c800019 0x14245aa0a2b006d6a806ac02b4e00da680a96a744ad3f24e015268068f8034640394901ca080a4b4052540292603492ca049009092048410141301e0940d0340681600e28006d02764693b2440162f0031767a6ba01b599b9aa806d440169b3c3450052e80a964014aa00a5101524802904054753a236034ae80e5640d2aa039510042e8021640f0aa008510042681e11405054028260340d01a059ec0b800b50005a04d49126a48800c5e9c22d4dd158018a401b5a9b1ab00ad380369a02a5a9a12b0069340549201a4500d2080a8e4034620694d01ca481a514072820184d00c2481e114030820183d03c1a80a0a80504c0681a0340b002d02640b804850005a7806d2e6268e00b430052780a92c0548e00a4300d1f80a8ec0546e01a33004a780e52c0728e0094300c9f80e4ec0726e019330149780a4ac0524e029230042781212c0b08e0084300c1f8120ec0b06e018330141780a0ac05054028270141300a08c0703e0381b01c0d00e05c0702c03813005a000a562542a92d1449489a00ad380169b2e24d951228028f65a46a0394902ca08121240908205940024204acd2a5468c01a4a9492300a8f80347a0393902c988120e40906200b4f00da5cbcd1c0168600a4f0352581a91c0148601a3f0351d81a8dc034660094f014a580a5280528f2c146004a18064fc052760293a0149bca04d8032660292f02c9700a4ac0524e029230149100213c0909607847004218060fc090760783700c1981a0bc09056068270241180a07c05036048190140b80a04c0502200c5f00e2dd1d15c018a600b5f015ad80ad68056af43356005a9806d3c0569602b4a015a3cf8d180368600a5f0052f00a96c054b402a579c92b00294c014a401a4f00d2700a92c0549402a479992300690c0348402a3f0151f00a8f4012be0595b034ab80254c0329e0594b034a380650c0527e0293b02c9c80a4dc05266029310149780a4b4052560292a01c94cc04a00524e0292603492c9c49005246029210042f81216c0f0ae0085300c2781212c0f08e018430141d80a0e809072028370141b00a0cc05062028270141301e0940b03e0481b0340d01605c0d02c048137c02a4380b0050b000c50929b600ad80092d11d164908aa470512480d80486889832012180010b91805400c264481121a0590b0248500a4440d21202804c5e0062ec88d763a6aa00b4d909a280a964054a20395901ca88164b40b24b2005e0242e802138010840483a8801b01e0980904a0481d0240d0160580902b08014 16 65535 7 127 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xf705d437a806a16d303a407382608dc0037e06a8ad500a9035202a00d400a7034e02980c41e37a26c04d011191220240088000399060204100010000 0x2a380149c580d700d6b044354035a857c970054a15e15c01ca8016480090702103402c1401e060018bc00c52005ad002d580969c01b4d03d2681e9140b29a059450042b012156b809c0484d00c1f0120e403064018310241501e0980903405816005ae002d20038a000b50005a0012160018d801c6800632003182b48b000c50ac9b6006d82b06a804858004280120e00306004a38025a4006d380969201b4200da08029380949200a42005208028f80347200a32005188028c2a627acd135a8896b604969e07a23035a68168bc096a64a951344a792a534d10098bc00c5d005af006d64016a400b51005a8002d3aac69200b42005a0d54978034b201a5200d288029340149400a4600d22d509100947c01a3da90aeb30556a027ad7135a702e8881569807a2e0350062f80317b348b79745ac9a2be05158018a600c52005af806d6c036b401b57bd9ab002d4c0369e04b4e00da680297c0f4b77625700529dd493ee049a07a4b01524db891de048a07a43015208068fc0347601a3700d1980257c0b2b769157004a9da053ec629a0594b01ca4d8451c9428a0594301ca08064fc032760193700c9981e4bc0b2575d12702c9180217c090b75b05aab82bd2c158010a60184f00c270061340307e0183e00c1d8120e4030660183200c1881e0bc090571a02a03c13b18098090460581f0240d9f00680b02e1b0160240980a961ec2a9320180062800ada2826c945354a01a25249b0054d13726401530002972784a801a4c9b1224c44a25e2494806c024304b84926a4692d1240162f0031768c6bb41355005a6d14d16884bc02a5d00527002908054753423601cac80e5440525a0292a0149301a49658248048590242880a0980f04a0681a0340b4ac491884b803950950920121427648929124 15 32767 7 127 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002c00ad0e2a38a02184830dfc47529bc66c0db006b05a814c792c146151804210fc33b10c4a2b18a0328009c1260421e07040850200002 0xc225f8092fa02801c5e0062e802d78096b200b52005a8802d400169d80349005a1002d040168000a4dbb922dd08f5e846a0094db50a2d9c4f49c26b7f05e0242cdf0148090a20084d0042500211ab008b5404400c1f0060f638054ce0263f00d09005af08a800a3400c1a32c0900146801834650125e0d01da468cd044648125e91b2e68d0f5464bca305dcd5005490ec244024343301919004802b5c03d2c3cc950030780183063812002d0001499510440052e00a0c0038b574456005af5ccd6ae46ac00b5200da7006d280368c01b420052f0029480349401a467991b01e8d6c027a03939b889a80e4c40f25b5f12503c2d5401580307a0283900c1a8060c40f05a07825005a400b1700f6b8f324c03d205bc172d68a80093400c1a08005001268018340f80a5acd007c268230440f00a5b51b2cc8d04f464b62305a8d50072903d144024340881903a02803b5c02cac13055003078018300e00a002d00012994d044004ae00e100038b567456005af598d6aca6ac00b5200da7006d280368c01b42b011e80a8e6c846a02a31004af00254803294019462609b0164d40b2555e12602c2d5301580307a0383900c1a8060c40b03a05815005a400f1700b6b84c14c02ca05881700747003938 14 16383 6 63 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xde01905ab0e2ecf5412a8015001d1a3a007400e4098092f025c04ac195802b004e109c01380240648009001200200840008000e831d0006680410001 0x98bc00c5d00dac806d440169a01b4503d2e81e9540b2ba05955cf02f0121740109c04849004210021040306c048350241501e09809034058160262f003174016ba00b5900daa802d440169a01b4503d2e80a9640f4aa02a5102cae80e5640b2aa039510042e806164010aa00851024248021040307a048350241501e09809034058160062f80716c038ae00c53005af81ed6c0f6ae00b5300da7806d2c0368e01b430052f81696c0b4ae00a5300d2780692c0348e01a4302d1f8168ec0b46e05a33004af81256c092b404957ce8ab00254c0329e0194e00ca680651c0928a0194300ca10124fc092760493a0249b81e4d8092660492f024958124a80924e059260249180217c010bc0485b0242d01215f380ac008530042900611c0308c048450241f80a0f8090760483a0241b81e0d809066028320241780e0b8090560482a02413816098090460382200c0f8060780303a00d6cc92b2601190016b804b48005a055819003078008300062e807154016ad92355005a7006d280168c00b42b991e80a8e73246a02a31b309e80e4e73026a039310042ed681540307a008390041a8020c63c054d00264000d098058016b000c6cc922c003142b26d99626c03d306545b00b2c19406c005ae002d70058b98c15cc38a83e0973162b806950c282e00f173182b98b150c392e01a940a22b98405c0062e614543080a19245e0062ee44d78036bb9025ec792ee38970054b2f5255c692900a944054a18a15ec48aee20570072b24f155c30a900e544072a18305ec102ec740a99e04c7f01a1280b002d300307801b4c 15 32767 7 127 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xea47c81b841f001df03827b000dd85bb017602dc25a03b0094c2a8034e839c033605f4f3e01770aee01dc039847006d81188531006004bc094468051 0x1c5e0262c807148038a201c50005af002d778669c01b4900da1006d0403681bc24d7f1228068f76446baf14d2c0a28064f74a26bc205e0242cefc148090a20084e004268060f40307401836ac01ad500d242054d90264180d0c0058058d807a687e93200213001080d602400da00068f2a606801a5c01420003178018b400c5600629002d77786abb634d00da4eecd140368200a5a0052b3f49180f48a01a3e00d1968c53407293ba14501ca081e4b74424a0084d01424802114010820783aa901b01e0b40f04a00c58016b601f1b1fa4b807a50dc0366cd15003468008346a8120068d001068d4024d99a0398911b0068d3024db2366d51a1ea8c9b4460d91aa00a9a1ca4c8048486b822348090078d8059682b0b2002130010802c01400da00064f29e0680195c01c28003178018b400c5600629002d775e6aba934d00da4eb8d1403683a324d01524eb4914054820095a004ab1585180b28a0193e00c990164ab4224c0084d01c24802114010820583aa701b0160740b02a00c5801eb60171b0ac2b805950d583669915003268008341580a0064d0010682a014d31a00d85105e06829014d4a366a11a09e8c9a7460d29aa00e5a06a2c804848170220a005007490039480152400a523466d806b68239b201ad83444d802a60d08b600e5800b240048381681a0160a00f03000c5f0262f003177966bfc835d00dad806d67886af8135500da9806d440169e00b4d005a5802d1f7c68a00b43de92fee49740f4b602a59db92bbe89540f4a602a510052780292c0148e00a4300d1f81e8ef6246e01a33d80afeb05740b2b603959d50ab9505540b2a603951004a780252c0128e0094300c9f8164ef4826e0193303c978164af4024e059230042f802178010ba0084f0042700212c0909200843004210021040307e0483bce81d55c0de9606c0183303c178120ae3e054078276881301208c0b03e0481b4080d01605c4e02c04813 15 32767 7 127 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1afb101af83af80af01a71095a39501950092859103910090028f81879076234f4e411c19cf150915001500081a080008000781030902020181018001800003 0x169e01b4bef9a3802d0c0149e06a4b0352380290c0347e06a3b0351b8068cc0129e0294b014a500a51fb228c0094300c9f80a4ec0527402937e809b0064cc0525e0692e0149680213c0b09605847004218060fc0b0760583700c198160bc0b05a0582b02c138160940b0460281f0140d8120640502e0281301408f6c490038a001b40ed09201a5000569c00b4ded926f489140147bda235034a48025040d27200931024248121040107a0583502c0e816054058bc00c5dee9ae806d67aa6aa01b51005a6f70d14014ba02a590052a8029440549200a41004ae80e564012aa0095101ca48025040525a0292a0149300e497b22480585d0242c816154090a20084d02c2280a0b40b04a0381d02c0af4c490054a003950e9092758170090a000b50005a07444900d28004840034a074cd2ba468c01a4ae892300a8f80347a0693900c9881a4a40324204839024188060b40b04a0581d02c0a80317bae8b5d545600629006d6ba86ac02b4e00da68069340549201a4500d2080a8e4034620194d01ca4806514032820393900c9880a4b4052540292601c92f404900b09a0484902c228121040307a05835014168160940703a058150062f80716fc28ae00c53005af80ad6c056ae00b5300da780ad2c0568e01b430052f80e96c074ae00a5300d2780e92c0748e01a430151f80a8f40547602a3a0151b80a8d80746bde234004af802578052b60295a014abf60558012a60095200ca7806538052960294a014a3f3c51803286019420149f80a4f80527a0292f01c9700a4b4010be0585b02c2b80214c0309e0584b02c2380610c0507e0283d0141d80a0dc0b06a0283301c1780e0b4070560382702c1280e08c0503e0281d0140d8120640502e058150140980a044018bc00c5a0062b003148016b400b56025a7006d340f49a02a4903d2280a9040b29a0394902ca280e504010ba0485500c268021240108a008410241c8060c409054078260240d016058018be00c5b0062b80314c016be00b5b005ab802d4c0369e07b4b03da3806d0c014be00a5b0052b80294c0349e05a4b02d2380690c0b47e05a3b02d1b8168cc012be0095e004ae80255c092aa00953004a900653c092960494a024a3d6c518032860493f0249d8124e80926e07936024998124bc092560492a0249381649809246008570042b0121540309e0184e024258121280908fcd04600c218061080907e0283e0241d8120e80906e078360241980a0c80905e0382e024158120a80904e058260241180e0880103e0081e0040e8071b0098b000c5000db4644d93866a80084c004205540d0018bc00c5a0062b003148016b400b56c89a3006d176c49a02a49e512280a9075229a03949e48a280e5040109a01849004228021040307b590359101536809908034310160062c0075b2b48d99135c00da871c9b00f4c1c616c02cb07141b0036980083c005260020d382049c0014 16 65535 7 127 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xee03988b2c0e482c8038c0b140e201c40186070414fa29e03360e6414c0196052a065404a0192052205bd10cd619002e085c00a8215000e381c00007 0x3b4c80d16a02456006d6a0135600ad3801b4d01a969ff25600693803a4900690801a4100690001a3e01a8e401a320068c40695a7d0559fe14e00e5240694200e504039400064e80193600a4b80292d0121240484101a0b44202501e0640681100a501fa2347d44d000a30002d41fa24400ad71f63447d88c1f73507d491003c5e003175fc35d7c4d5400b4d7ecd1400a5e00a96400a5200294400a5000293806a4900290800a4101a8e9f92367e05780295901a5480295100a5400094a0025180693a7d04d80392e00e4b4048590121440682d0f0094058190160440293000a94002950012141ef2447ac51001a30006d41ef2447b0d11ec2307b4d41eb24400a931f245a7c515801b5a7c0d5803b4e006d3406a5a7b895801a4e00a92401a4200690401a400068f806a390068c801a3101a569ea1567a45380294901a5080294100a5000193a0064d80392e00e4b4048490121040682d0d00940581901604400c5f00716e1a45700314c00b5f002d7806b5b01ad6806b57850d5800b53002d4801b4f006d3806b4b01ad2806b47828d1801b43006d0800a5f00a96c06a5a01a95e0425600294c01a4f00a92c06a4a01a91dfd24600690c03a3f00e8f803a3d00257c0395b01a568069577cc5580095300653c0394b01a528069477a05180194300a4fc0293e00a4f40292f00a4b80392b00e4a40292300a488039217784800085f01616da005700214c0184f01612d5d04700610c0683f01a0f40583b0120e4068371040d4058330120c40282f0160ac0582901a09c028230160840381f01606c0781901605c0381301a045e025c798551e025c79055000c50794db002b6078c9b003a6077c8d1e216c00a5a1d516400a5800095c7705500194c75051000b4078097006a5000a561d2154768511d1134 15 32767 7 127 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x810a69303ed53e01351235003304328132013200281428002800280028002604240423812301230019141881178217011602158104a204010283018201010002 0x884d2a2034600692a1f24600e8f801a3d00a4e4029310120e405831002d3c01b4b894d1c00b4300293c02a4b01a91c00a430068fc02a3b01a8dc01a3300253c0394b00e52803947888518009430064fc0393b00e4e8039378784d80193300a4bc0292e00e4ac0392700a48c0292200213c0584b01611c008430060fc0583b0160dc0183300a0bc0582b01609c0282300a07c0381b0160640381700e04c0381100317c01c5b8f515c00c53002d7c02b5b01ad5c00b53006d3c02b4b01ad1c01b4300297c03a5b00e96803a578e495800a5300693c03a4b00e92803a478d091801a4300a8fc02a3e00e8f403a3700e8d402a3300a8c80095f0025780395b00e568039578bc558009530025480194f0065380394b00e528039478a4518019430065080393701a4d80393500a4bc0292e00a4b40085f01616c0585700214c0184f01612c0584700610c0283f0160f40583b0160dc0583500a0cc0382f00e0ac0582900e09c0382300e0840381f00e0740381b00e068048198980600381700e058058158740500381300e045e01200031421b36c01ada20f36401ad8000b5c860d5001b4c838d1002a6880899208254804910039687c4591fb1547c0511df12000714001b408008d1ef134002d7000c5c01b17800c5d864d7401b5983cd5401b51002d361834585c97806a5d01a8e9ff2368585780695d01a4e9ee1368541740485911c154048518489721115c84017004850002d4000b4081c911fa14400293000b4c00317a1345a83d15800c52006d6a0e35601ad3801b4d01a96a0625683493806a4d01a569f91568305380694d82c134048491101140484100e502072347ac4d000a30002d420724400f17002c5e0031760935d808d5400b4d820d1400a5e00e96400a5200294400a5000293806a4900290800a4101a8ea062368145780395901a5480395100e5400094a0025180693a7a84d80292e00a4b4048590121440682d10c0940781901a0440393000e94003950012142002447d451001a30006d4200244 16 65535 7 127 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd207051c006f82be02959a4068049e0a7808566140820e08081058de63018815f0d7c05e0501e4000f4311b03050c0030002280800008000 0x29580031423f36c00ad8003a688dc9923b2548d89123e16c00e5a22d16400e5800095c8c85500194c8b051227018894052240148ac4d22301400f17800c5d8f0d7637355002d363b34500a96402a518e85780395d0025380094200e4ea2a13601a49803925012164048510160b40582500e0740381a00e058058158880522101400a941e415c012142200148c45121f0148e116a37456006d6a3635600ed3801b4d00a92402a4100e56a301568d45380394d0064f80193201a49803925012124048410160b40582500e0740381a00e0580581587805001c50006d02311348c491003c5e0031763335d006d662d355006d4400b4d8c8d1400a5d00296406a5500294400a4d01a9140095d00a56400955002544039490025040393a8c04d80392d00e4940585d012164058550121440582d0160961225c002d4000b408ac5122b24400317a2e45a8b515800c52006d6a2c35600ed3801b4d00693401a4901a91401a410068f406a3500e56a2a156006534029490065140194100e4e40193100e4b40392501613404849016114048410160b405825002d022825c00a94000b4f006d2e27347002d0c00a4f00a92c06a4700290c01a3f00a8ec06a370068cc0094f00e52c0394700250c0193f00e4ec039370064cc0292f00e4b40392b00e49c0392500a48c0084f01212c0484700210c0183f0120ec048370060cc0282f0120b40482b01209c0482500a08c0381f00e06c0381700a04c00b4000e5622015488c5121f13400ed3800b4d890936202450028f62323500a524029410121240584100a50005840 14 16383 6 63 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7809b199a819884978297808b198b008983898089017a1e7a007981780378007781689e68806703512c4e854e804e80498a498048824880438a2bb001550002 0x2c5e0031766035d96cd5400b4d97cd165e25e00a97400a4e00290802a3a9388d80395900e5440292601a494048590121440282d00a0a80282601e0964602401a07407815914091e625c00e540048509100925524490c0925c45a96d15801b5a968d5802b4e006d3402a5a95095a5924e00a93401a3e0068c80394900e5040292601a494048490121040282d00a0a80282601e0964202401a0740781500714001b409548d25524400b17800c5d95cd7401b59944d5401b51002d365634500297402a5900295400a5100a92400a4100a8ea542360025740095901a554009510025340694500a4a80292601e1740485901e1540485101a0740781584457000b50002d024f24493c91000c5e94916a5145600314801b5a940d5802b4e006d3402a5a93895801a4d00a92401a4500690402a390068c40194d006524069450065040193d01a4d40292a00a4980784d012124078450121040681d01e05400b4093057003950002d3c01b4b92cd1c00b4300293c02a4b00a91c00a430068fc02a3b00a8dc01a3300253c0394b01651c009430064fc0393b0164dc0193300a4bc0292b00a4a80292700a4980292300213c0484b01211c008430060fc0483b0120dc0183300a0bc0282b00a09c0282300e07c0481d01206c0481701205403813002d0002a589109524724490c8d002b4e002d364824d91091400a3d91c8d4049490165040384900e1040594000e1024534a910d1801a4a90c91802a3e0068f4049390164c40383900e0c400b4f006d2e49347002d0c00a4f00a92c02a4a00a91e4624600290c01a3f00a8ec02a3a00a8de422360068cc0094f01e52c0794700250c0193f01e4ec079370064cc0292f00a4ac0592900a49c0292300a4840084f00e12c0684700210c0183f00e0ec068370060cc0282f00a0ac0382900a09c0282300a0840681f00e06c0681700e04c00c5f00716e6145700314c00b5f00ad6c02b5a00ad5e5d356002d4c01b4f00ad2c02b4a00ad1e58346006d0c00a5f00297802a5b00a96802a5794c95800a5300294801a4f00693802a4b00a92802a4793491801a4300690802a3f00a8f802a3d00257c0395b01a55c0095300653c0394b01a51c0194300a4ec0293a00e4e40293700a4d80293300a4c40292700a4980692500217c0585b01e15c0085300613c0584b01e11c0184300a0fc0283b0160e40283700a0cc0283100a0bc0282d00a0ac0282a0120a64a02800a09c0282601e0964102400a08c0282100e07c0681d01606c0581701e0540381384855228018 16 65535 7 127 11 2047 22 4194303
def cc_34_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf90bf2038cb7101e103ba13406e781ce037256e405c01b8016e06dc05b01983d241a440c7038d031a02300b71e6d02d0145e88b01140406440808002 0xb17006b5c83493006a409fc57000c5e00314800b5a002d5803b4e006d3406a4d01a9140095600e5567d14e00e5340193e00e4e4019320064c40392a01a4980584d0161140381d01605400b5c002d2001c50002d4000b4000e56000c6c0071a000c640031827b4580031427a36c006d827935400e5600095000e4e00193000e8e003b48006d3803b49006d0801b4100293803a4900290800a410028f801a390028c800a310028c27413d7bc4d67212d7e84967003d0d80d66902d0f8096742549c8d127024400f17800c5d002d7801b59002d4800b51002d4000b4e9dcd2400b42002d067625e00696401a5200694400a4d00292800a460069167524400e8f801a3d9cc575ee1559c44f5f91359bc174350559a00f43d0350131700194c0065000585812c1503301400217000b409a45100084c00e50269244003179a845a9b115800c52006d6a6b356006d3401b49006d1401b4137893402a499a891402a4101656a6815600653403949006514019410021780085212c118058450060e8018360160a8dc0260160680581600293004c5c016d726615c12c1300584000317c00c5eaa916ea745aa8d15e9145600314c00c52002d7c01b5b006d6801b57a2cd5800b53006d3c03b4e006d3400a5f01a96e8625700294e8524fa0093406a4b00a9267e24782891406a4300a90401a3f0068ec01a370068cc0095f00e56e7c15a9e055e6e15600254c0194f0065380194d0064fc0193e0064ec039390064cc019320064c40692f00e4ae3412a01a49de812600e48c0085f01616da405700214e6d04f99c1340584b01212665047128114058430121040183f0060ec018370060cc0682f0160acdb02701608c0381f2800740581b01605c3201500e04c02a588445524c01800314002b6896cd925f354968d126326c00a9a25126400a98000a5c95895001a4c9409126216c00e5824b0289240924802493c8d247024 15 32767 7 127 11 2047 22 4194303
def cc_34_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x90023048c0224389022408902183860218086021808211a1a66099416501940620cfe33f00ec4380cd042a28906210c84020047c10178001 0x8489729c15ca60170078500031729c150a4c14004c5ca6457298150a5097007a50a4c5705005ca8917800c5da84d7801b5da8097a9f25da7897002a5983c9569d25200a94402a50a6c57a9a15d8dc4a9f1126a5c17a9605da541700485913c156920520121440485028c07438015002d300193c006d3001944a384928d01400717800c5d002d7803b59002d4800b51002d4000b4ea40d2400b42002d0400b4000293687245a108f60e235a3c57803959a30548039510025340094a00251a791459d45100193e0064f63612a7c04980084d6941166b03d1380d4a201d0dc056884540028d0019347b449000a340064d1ec124a20d02072347bc511eb124a291b28346883d19289460a1cd5002a48818910039687b8591ea12400ad7006a588349500193c0064c1e9124002d0000a4c9c851000a5c00a4c001c5aa1115800b5ea0cd6a82356002d4801b4e006d2801b46006d0800a5e00294801a4a00691a0d23601a8d40695a9c45580193d00a4e4019350064c40692d01a494de03d0120e6810350120c40682d37409400b48 14 16383 6 63 11 2047 22 4194303
def cc_34_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa681a405a400a400a204a0839e84998a9686960194839401851e8481820559d159804e96409c194f148914801480079a07800701070002890201018100030000 0x316002d6c01b1b21725c01a942be16cae515001a340024d1f71240068d0009347d8492b9340800911fa1347d4492bc46caed1a20f464ae9182b835400a9a1ff26400e521f91447d049004d6c002570009500161a0550640ec0500185c006d02701340060f00395000317400c5900315400c515b4d7401b59ad4d5401b51002d36b434538897402a59acc95402a5100257403959002554009510164ea6f13615415805855002128008460060f8018320160a8e002601606805816002d7004d6c0171b2b116c1541700585000317c03c5e003176d135fb38d7401b5b006d66ca357a44d5401b53006d4400b4f002d3400b4b002d1ec4345002d0ec325fafc97406a5b00a966bd25785095406a5300a94400a4f00292c00a4700290c01a3f01a8eeb72370068cc0095f0025780095d00253c0094e00252c0394900250c009420025040193f00e4eead13a9e04de6e1360064cc0692f00e4ae3912a01a49df312600e48eb605fac81740585b012166b0057150154058530121440084f00212c0084700210c0183f0160ed690370060cc0682f0160acdf02701608c0381f2940740581b01605c3a01500e04c03c5e00317401b59006d4400b4d006d1406a5d01a956ae15e00e5740094e00e524009420025040193600e4d40392a01a4980585d0161540381d01605403c5e00317400b5d002d6401b55002d4400b4d006d1406a5d00a96406a5500a9440095d00656400955002544039490025040193d00e4d40392a01a4980585d012164058550121440381d01605400c5f00716c01c5700314c00b5f01ad6c06b57002d4c01b4f006d2c01b47006d0c00a5f00e96c03a5a00e95ead25600294c01a4f00693801a4d00691c03a4500690c01a4200e8fc03a3b00e8e803a3701a8d803a3300257c0095e00e56c0395a00e55eac15600254c0095200651c0194600e5140393f00a4f80393b00e4e80393701a4d80393300a4c80192f0064b80192d00217c0585b01615c0085300613c0184b00611c018430160fc0583b0160dc0583300e0bc0382d00e0ac038270160940382300e07c0381d00e06c0481900e05c0581500e04c038110035b2a2564a4119000b5c00ed2000b409dc5900193c0024c000c5d00715400b56a88d5400b4e006d2800b46002d0a8323d00a8e6a923500a8c40095d9ec5540193d0024e4009350024c63812a7c8499a803d0120e6a80350120c4a401d0e405400b580031b2a24580031427a36ca989b006a60a945b2a406c01618000b5c002d7002c5ca6417294050 16 65535 7 127 11 2047 22 4194303
def cc_34_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb585b286b201b083b080b001af81a09ea0019d857551671c3fcf3b093b003b002e1a2e002d812d8029092802278127802780260314a3118610030f810f01001e 0xf17006b5cb7c9720c14c01a50004c5c00693001a4001e160f10543900900085c002d02da244002132da24400a90000c5e6d516adc45600314801b5ab6cd5801b4d006d2401b45006d0407a5ab6495801a4d00a92401a450069045d14d00e526d814500e5040085e002148f104601e1140183a0060d80782a01e0980781a16c05800a4c01317007b5cb58970f104c01e10000c5f00317b1445bc4516b0d457bed15800c5300314800b5f006d6c01b5a006d5ef5356002d4c01b4f00ad3801b4d00297c02a5bbcc96aef257b9c95800a5300693c01a4e00693401a3f0068f801a3b00a8e401a330068c801a3100257c0695badc55c00953b9853ee014d01a52c03949b7851e0a14501a50c039410064fc0193b0064dc0193300a4be5812d01a4ac069277f44940292300217c0785b6c415c00853b7413ed704d01e12c04849b5411cf004501e10c048410060fc0183b0060dc0183300a0bd3e02d01e0ac0782738c0940282301a07c0781b16805c0681300317800c5a00315800c52002d6800b5600ed3801b4d01a93402a4901a91402a4100257403955006534009490025140094100e4e40193100e4a806926016134048490161140484100e0740581500317c00c5b00315c00c53002d7c00b5b002d5c00b53006d3c06b4b01ad1c01b4300297c00a5e00297400a5700e95400a5300294801a4f00e92c03a4a00e91e7c24600690c03a3f00e8ec03a3a00e8dc06a3600e8cc009570025580395500653c0194e00e52c0394a00e51ed314600650c0194200e4fc0293e00e4ec0393a00e4dc0693600e4cc029320024bc0092e0024b40085f00216c0085700214c0184f01612c0584700610c0583f0160ec058370160cc0382f00e0b40382b00e09c0582500e08c0381f00e0740381b012064038170160540381300e04401c6c00f16000c50006da2a1364b24d500094c0025027613400317800c5a00315800c52002d6800b56a84d1801b45af093402a49b4091402a4100253401949002514009410064f67a1358f04a9fc1265b413404849b3c114048412a00744001500316001d6c9ed1b2a135c006d42cd26c01a982cc16cb2c1b005860006d300093c00293000934b1c492c601400717803c5900714801c5100714000b5e002d76c934e006d2401b42006d0401b40b08936182450068f6b8235b2057803959b14548039510025380094d0064f40193a0064da791359d44d23b12a7ec49ab404d1601140183d5a80d4a701d0fc05402c6c01a9a217264002530009407e049001b400068f2741340069700294000317800c5a00315800c52002d76c2355af0d3401b49b04d1401b4100296800a5685c91806a450068f801a32002534029490025140094101a4ea7313601a4b40692538813404849b001140484101a0b4e1025 16 65535 7 127 11 2047 22 4194303
def cc_34_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd203480ce12d1ab20ac41b102c40ae0e2e38b01d567405cc16f1188d61058014b552c04a052804904ade2518901210c84020047c10178001 0xbf8972fd15c016540f605cc3117800c5dc2cd7801b5dc2897b0925dc2057b0715dc185700395983c5570415200e5440395096c4b602125c0417b0005dbfc170048593d4156fc052012144048505040b4e8025002d3001a3c006d3001a44be0492f702400717800c5d002d7802b59002d4800b51002d4000b4ebe8d2400b42002d0400b40be497802a59bd894802a5100293400a4a00291af0245bb091001a3e0068f40094dae0516e413d8384d65a12d8044940084d6c8116db03d3d00d54002d39c09400c5e00314800b5a002d5802b4e006d3400a5600a956f424e00a93401a3e00a8e401a320068c40694d01a5140292d01a4940784d01e1140282d01e09400b5c002d2001c50002d4000b4000a96000c6c0071a000c64003182f2458003142f136c006d82f035400a96000a5000a8e001a3000a8e002b48006d3802b49006d0801b4100293802a4900290800a410028f801a390028c800a310028c2eb13d8004d6e312d81c496e903d3980d6da02d3b4096eb244ba491002c5e00317400b5e006d6400b52002d4400b50002d3aee349002d0800b41bb497801a5900694801a5100293400a4a00291801a45bb091002a3e0068f6ea15d7fc556e213d8184d6e805d394156d903d3b00d403c5c00693001a4001a5620c1547f84900095c002d02e3244002532e324400a90000c5eaed16ae545600314801b5ab90d5801b4d006d2401b45006d0406a5ab8895801a4d00a92401a450069040095e00254a0c14601a5140193a0064d80692a01a4985d04d012126e10450121040681d17005400a4c 14 16383 6 63 11 2047 22 4194303
def cc_34_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x998399018a1e898187055ed15e805396459c1e4f1989198019800c9a0c010c000c00078907010681050305000383038003800380018401800180000300000000 0x6d02e92340060f002a5000317400c5900315400c515e8d7401b59c7cd5401b51002d371e34500297402a5900295400a5101e8eae823618457403959c74554039513ec15807855002128008460060f80183201e0a80782601e0685f016002d7004d6c01f1b31b26c3ec1700785000317c02c5e0031773535fcc8d7401b5b006d672e357becd5401b53006d4400b4f002d3400b4b002d1f28345002d0c00a5f00297800a5d00293c00a4e00292c02a4900290c00a4200290401a3f00a8ef1723abbc8dee72360068cf2715fc8c5740695b00e567211578505540695300e5440094f00252c0094700250c0193f01a4ee861370064cc0292f9744b40692b01a49e0412500a48f2005fc701740785b0121671a0573e8154078530121440084f00212c0084700210c0183f01e0ed760370060cc0282f50c0b40782b01e09cea02500a08c0681f01e06c5e01701a04c02c5e00317401b59006d4400b4d006d171825e00a97400a4e00a92400a4200290401a3600a8d40695d01a5540292d01a4940785d01e1540282d01e09402c5e00317400b5d002d6401b55002d4400b4d006d1400a5d00696400a5500294402a4900290401a3d00a8d40695d00e5640695500e5440292d01a4940785d012164078550121440282d01e09400c5f00716c01c5700314c00b5f00ad6c02b5a00ad5f17356002d4c01b4f006d3801b4d006d1c02b45006d0c01b4200297c00a5e00a96c02a5a00a95f1625600294c00a5200691c01a4600a91401a3f0068f801a3d00257c0695b01a55c0095300653c0194b00651c0194300a4fc0293d00a4ec0293701a4d40293300a4bc0292d00a4ac0392900a49c0692500a48c0292100217c0785b01e15c0085300613c0184b00611c0184300a0fc0283d00a0ec0283701e0d40283300a0bc0282d00a0ac0482900a09c0782500a08c0282101a07c0681b01a05c068130035b30c564be919000b5c00ad2000b40bb899001a3c0028c000c5d00715400b56c30d5400b4e006d2800b46002d0800a5dbc895401a3d0028e400a350028c6bb13d00e4e71313500e4c65c12d80c495b503d0120e7120350120c54202d3a409400b580031b30c458003142f136cc409b30f16c01a5830e06c01e18000b5c002d7000c5cc14542fe05000f1730305cbf41430525c8445730205c01614004c5cc0c17302050 16 65535 7 127 11 2047 22 4194303
def cc_34_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb402b185b101b002ad85a68e7bd66d9c464f418941804180349a3401340034002f892e822e012e002e002c831b231806178116031581069e0601038500860001 0x1e50005840002d0004858cf8151c10445f80d000b4001e50005840002d0004858cec151c00445f40d000c500125a3401646fc5517c1446081b00085c0061500184c0021133f03ccf40d33c02cce809000c5f00717800c5d002d7c00b5e002d7400b4f002d3800b4b006d2400b43002d0800b41002d038925fe109777f25b00a96778257bec9576f25300a94400a4f00293400a4b00291f2824500290c01a3f0068f401a3b0068def52350068cf6e15fda45776415b00e5675d157a445575415300e5440094f0025340094b00251ec414500250c0193f0064f40193b0064de8b1350064ce6112f8f44ae1a12778448f5305fd381774905b01216742057604157390530121440084f0021340084b00211dbe04500210c0183f0060f40183b0060dd7b0350060cd4702f48c0ad000272fc08ca901f21406c6201705004c00c5e00316800c5600314800b5a002d5802b4e006d3400a5d00a95401a4d00292400a4500290402a390068c40694d00e5240694500e5040292d01a4940784d012124078450121040282d01e09400c5f00316c00c5700314c00b5f002d7800b5d002d5c02b55002d4c00b52006d3c02b4b00ad2802b47bccd1801b4300295c00a5600a95401a4f00693802a4b00a92802a47cdc91801a4300690800a3f0028f800a3d00257c0095b00255c0095300653c0694b01a51c0194300a4fc0293d00a4ec0293701a4d40293300a4bc0292d00a4ac0392900a49c0692500a48c0292100217c0085b00215c0085300613c0784b01e11c0184300a0fc0283d00a0ec0283701e0d40283300a0bc0282d00a0ac0482900a09c0782500a08c0282101a07c0681b01a05c068130071b002c5800314001b68c2cd932d35400293000a40bb48d000c5e00316800c5600314800b5a002d5b0b346006d1400a4d00692400a4500290401a3dbc48d68a14d00e5273414500e5066012d8244957a04d012127330450121054602d3bc09400c580075b2f246cc2cd7001b50cc49b33016c01a5832f06c01e18001b4c0028f000a4c0028d32b124ca809001c5e00b16401c5200714401c50002d7800b5dcb4d3801b49006d0801b41006d032c25e00a9672925200a94400a4e00293401a3d0068e801a36bc08d6ec234c94536181450064f68713597c4b608125c78134fe0450060f5770355140b4ee02500f5b000a5c002940069688585920512400657001b40bac8d00193c00a94000c5d00316400c550031468a35d006d6726355006d4400b4dc94d1400a5d00a96400a5500294406a3aba88da1615601a5540094a0025180193e0064c80692a01a4986105d012167240550121440681d18005400b5c00f5b006c6cc889b21615c01a54004d6c00297000a5001e1a0fb0643ac0900185c 16 65535 7 127 11 2047 22 4194303
def cc_34_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x821bc29e00e65720b809acad41681319555c96a4b0240d2008a32bd15049884822210e186843021708a0c4c2203065030004a001 0xb40a4c5700595000f5b36346cd88db000b40d849b360260a6c5735b150d7c1b35e06001a9435c15cd6449005850d5805000b4001a50005840002d0003958d64552c7144a384d000b4001a50005840002d0003958d58552c6144a344d000c5000e9a35b264b149528c244a685b00095c0065500194c0025135a13cd604d357018d5405004d6c00717000c50002d7000b50002d034d06860c191c20445fc0d35215c00e540f605cd4097002a5014017000c5d00316400c5500314400b5d006d6400b55002d450125d00a9675125500a9446315d00e5674f15500e54583056d301540084a0021180183a0060d94802e304088aa01e05804b410543e097002a501445700395000314000b40002d4000b400031434d16c0125834c064d2c1534a044002d7000b4c002d7000b4c0028c000b40614170078500028c000b40610170058500135b34846cd1cdb000b40d189b345260d105b34316060c1734005001e94005950d041733e024cec05000b40 13 8191 5 31 11 2047 22 4194303
def cc_34_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf22ee2ec1e63e41de3caaca0c05be1ba2b05ae1aa2a0584e70a7006a36a064331a2e12642221e21260e20a2081023001 0xb5c002d3000b5c002d3000a30002d030525c01a94000a30002d02fe25c01e94002d6cdf91b37d36c002d030a25cdd89437c16cdec5837a06cde41837725c01a5437412401e14371024002d000694001e10000b4000a96374254cac912f8234002d000794001a10000b4000a96371254ca8912f723400314002b68dd8d9329354bd8d130926c00297001a5400693000a44dd44a373124dc80a37002400f5b001c5c00314000b5c002d4000b40da05a29b164b205128f1348445736d05c0121436b25c00a9405115c00317400c5900315400c51002d7401b59002d5400b5186c97402a59db095402a51a6c55b67155002528009460064e8019369884b9e312218c17404859da81540485121c06418011d705521225c00a9405005c01214000c50002d0000b50002d0000c50da09b003a60d9c59366154d9451000b5c002d3000b5c002d3000a30002d029c15c01a54000a30 12 4095 5 31 11 2047 22 4194303
def cc_34_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x17aaf0583b0148cfd1c128840861006 0x2d6c00717000c50002d7000b50002d0383268c289932c244be48d21225ce20170048503e09738615c00e54000c5d00316400c5500314400b5d006d6400b55002d470a256e0895400a4a00291801a3a0068da1b15d00e5678715500e5463f1297944850105d012167850550121452502930c08777254844570039503d81700485000314000b40002d4000b400031438336c00ad8382264e0495380244 11 2047 5 31 11 2047 22 4194303
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_28 (Nat.sub p 896)) (cc_34_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_34_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_34_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_34_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_34_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_34_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_34_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_34_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_34_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_34_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x3394bfc405ce14aaf0c573850ab9ca5de01b6700993804a9c0244ce52def31b3796d9bc96cde4b06f21b3790c19ca57ddd2e6e0d9370251ba254dc0926e00a3714a9b8024ce529e7257f6d0b9b5255dad2e6d4157392bbb2a6cd94b26ca553652899c95bd7a366bcdb35e4d9af260d78366bc183392afae15cd55326aa4f3592a9aa934d540c6ac553550299c953ce42fea45734f4aba825cd3caae721774a2d9a5064d282a694113390b7a1c6cd0db66869b3434c1a196cd0cb067215f410b99d164ce81e67c1533a0699d02ccec2a674093390a600b47cdd2300292f1a6bf99945ccc22e34d772f4d99796ccbc36634d5f2969d94a5eca892654093294a58d345c68afe48d572468b92055c68aee449b31a2af8d05fc75aae3ad171d2ab8d05dc6d3663415c0148f8c25ec59ab62c958014776ac5bc489ae240d6d58b58726cc38b661c1b2d58af7e45ebf1af5f897afc4bb7e15ebf0aedf8573054b97e152c082e604142fc0bd7e05dbf02e5fa972fd2b97e052b562b5ecd26f64bd7b924bdc125ec94ad56ad7a24eb552d5e1162f06d978354b552bdd0d26e84bd74244bad225d0576e94897405db552b5aa53ee18ad70b56b8d225c295ae108b6a94db7d2e5aa51ed509f6c456b61ab5b4912d84ad6c145b5426dac972d508e00a37b4ca300252eb06bf67a45b3c22d60d76cb4d96596cb2c36560d5ec569d6295eb189258c052c52a558345ac12fd80d56c068b60045ac12ed7c5b2b04af5c46cae234571182b96815c354ac11bd6017eb36ab59b45acd2ad60176b12d958057004a3d5c57aac4ad561560049dccb16ea846b540359962d5489b2a42d95206c9962bd2517a926bd4925ea492ed24972924a54e150a48af524576982b94c150a482f524176920b949a5ca4cae52414a658ad46349a30af51a4928d02946152995ab50f1b2878c144340a1daa4ca95e6549f40c56a05ad502d5a8106b32a4d9fcae4ca91e7d29d3295a9e62c4f2db2796a9329579bda4cde97a6f4893a2549bcaece4d126f27b382449bc2ecca55a6509f344569a1ab4d0916694893415699426ccc5726508e00937989364c45b2418af2f35d979a2cbc97a416ad2cc5a9662b4b2d5a5949d20b46951aeca8d16554892a2369052b49d16a4e8ad2735693d2249c95a4148d2615c92da3c820a24268f23a4d91d1ac8491a4369521b4690d234848da410480092f8f9b647c5b21d8af1d35d8e9a2c7457a1d4ad1ac5a8d62b46ad5a3529d0ea468c1aec60d163148918136874ab45516a2a8ad153568ad2245455a1d28d1425c89da3c3a0621e68f11a4d88d1ac3c51a1f6950fb4687d2343c4da1d0280092b86db63d115e156bb0ab458552f42a57a150baf435682e2d420972102b90805c82e2b416d5a0b49d0594e82c26bd0d1a056bb02b4581d2240a8da052bcf42567fa2d3fd159fe6ad002447f92b3fc539e848cfa35d7d1a2bf4911f446cfa15e7d5a83ec8c1f5488fa1367a0ab3d3169e98acf4b567bd223d2959eb6a0f62307ad223d2559e929cf414600493bcc551e26d8f2154789363c45b1cf8aef025c77da3b9e8d1d96baecb4576926bb48d5d9248e79567422d3ac171d08ace8356745a53a2d19d148ce812473ca300248dcd08c0084b681afb92915c928ad035d7153638a5b1c50d8d03576fda737e179c0048e00146fc29340d15a04bedd3556e9a2b74515a04badc06c6812bb651b1b28d0d94606cda0364d51a046ed015f6b5aab5ad15ad48ad015d6ac3634055da58d8d2c686963034cd01a56a8d0137685b63429b1a12d8d012700423b3c1799c2acce0560041da9716d9846acc13552e2d3289b1942d8ca06c52e2bb05179826bcc125e6092eb04971824a4c595c62ca8304579822bac115c61d2e304549842a0c20506082f3041754b8acbe3495f02f2fa0917d028be05252dab2ef1b1778c0bc3405ddaa29695d4b49eb8c565c5ad2e2d597126aa5a4d5bc2e29691d6a8d8b54605ada02d4d514b2aea594f5922b2c8d69646acb223552ca6ac41714b28eaf35c5792e2bc5714b24eae04e52c2d2b1161586d8ac35452c2ba98d254c4bca624454d2a29857551688a613d53d2a2981754d688a603d52c2b0020dd484d8a406c49e2ba88d754468aa225e49dab27f1693f8ac9fb564fd2724ed193a6ba9d3454ed222748d9274ac9a45a4d22b268d59354889a25649d232641713168e939284a1a3a5a9352d46a941464a5a5252d192948c9413649c920020bd246d89206c40e2ba40d752068a9005e40cab2371691b8ac8db5646c27206519166ba8b34545d2222c0d9030ac8845a4422b220d59114888805640c2321c9710d68e8182c411a3a129350946a82046415a520ad190548c8203640c120020ad016d8634573edae9f6d14fb4bc7d95d3ec2f18cd58f18b47b25c3d8ae1ec170f18ac78b563c5271e2534f109c633463adae9d6d14ed48875a363ac2f18c958e48b472456391ab1cc910e44ac7204e319231c0db0e04d87006c318ab9b8d70dc4b86e05c318a39a4d74d268a6c2443491b1a4578d36a06a23034d221a44d8c60ac63c5a31e2b18ed58cd48863a56325a81948c0c94886395631ca718c1180104e62054301b6184150c02d86006c2b62b97c970bd68e569342ddae96ed14b849a5c2352dc1215a158ae8b45a15c2ba2b15cd58af69457b462bd2315c090ad08c008232a8b61541b0898ae5335d299a294c578894ac50c5a2862b142d58a129c44a46271ae938d149d4884e136224ab12d168968ac4b35625d2212c5588928c4a05c24da39124f08a68e47a4d23d1a9145188b69445b4622d231144d8892680081f2193610c1b0658ae4135d209a2904178652ac3ec5a1f62b0fad587d09c329461e1ae8f0d14794883c0361942b0e5168728ac393561cd220e41586508c3815c1bda38ca0f06668e35a4d1ad1a8cc1186769433b4619d230cc0d8650680081b18d3603715c5f4d82f96c17c36036d5c5b4b82d95c16c2e036d1c556ba2ab451552e8aa578550bc0da5612e2d0a0970502b82805c12e2b096d584b49a2594e12c27036918426b42435c109ab084d28458b0213461092b0849181b46c1db5d0eda287c9103b26c1d9260ec2f036558338b419c560cdab06c910332ac199260cc27036518286ba143450bd220504d82824c1405e0a5a80548c0294881403606c2b0391681c8ac0e35608d220385581c24c0f35007d1803c9101c0ac0e04e06c2300205c190a80aa6c05c2a02a5b0150d80145704cae024d1c022480635d031a281a9340d46a060140082b007168094b801c5600dab008d280468c0224600c0a004118010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 906 bds_34 (dagTraceF m_34 s_34 8 f_34) (cur_34 0) s_34 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 608 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_19 : treeBlockF 608 640 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_20 : treeBlockF 640 672 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_21 : treeBlockF 672 704 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_22 : treeBlockF 704 736 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_23 : treeBlockF 736 768 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_24 : treeBlockF 768 800 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_25 : treeBlockF 800 832 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_26 : treeBlockF 832 864 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_27 : treeBlockF 864 896 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_28 : treeBlockF 896 906 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nj_34_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_18 (fun _ h1 h2 => treeBlockF_at nb_34_19 h1 h2)
theorem nj_34_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_19 (fun _ h1 h2 => treeBlockF_at nb_34_20 h1 h2)
theorem nj_34_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_20 (fun _ h1 h2 => treeBlockF_at nb_34_21 h1 h2)
theorem nj_34_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_21 (fun _ h1 h2 => treeBlockF_at nb_34_22 h1 h2)
theorem nj_34_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_22 (fun _ h1 h2 => treeBlockF_at nb_34_23 h1 h2)
theorem nj_34_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_23 (fun _ h1 h2 => treeBlockF_at nb_34_24 h1 h2)
theorem nj_34_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_24 (fun _ h1 h2 => treeBlockF_at nb_34_25 h1 h2)
theorem nj_34_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_25 (fun _ h1 h2 => treeBlockF_at nb_34_26 h1 h2)
theorem nj_34_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_26 (fun _ h1 h2 => treeBlockF_at nb_34_27 h1 h2)
theorem nj_34_28 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_27 (fun _ h1 h2 => treeBlockF_at nb_34_28 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := nj_34_28
theorem lb_34 : LowerBin m_34 s_34 g_34 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0x3333333333333333
def s_35 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_35 : Nat := 0x113131313131333
def ep_35 : Nat := 0x1200002000001200000000200012000000000020010202020202020000000000000000000110101010101000
theorem epk_35 : ep_35 = edgePack 0x3333333333333333 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_21, s_21, 6, g_21), (m_23, s_23, 5, g_23), (m_26, s_26, 5, g_26), (m_30, s_30, 5, g_30), (m_9, s_9, 4, g_9), (m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_21
  · exact lb_23
  · exact lb_26
  · exact lb_30
  · exact lb_9
  · exact lb_1
  · exact lb_5
theorem sub_35 : ∀ b ∈ bds_35, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd881d782d701c6229b569b009a029a0099029900920e92008e87772f76817503750074816c905b235a815a80580556835680558255014d103ba314ce00a80001 0x7c8c02035007891003a4c09916825456006d6824356012d3801b4d00a92402a410165682215600653803949006508019410065000193e0164e4019320064c40592a0844980585a0741581c04e00e1240584200e104038400060e80183601e0b8058220120780481d00317c01c5b18915c00c53002d7c06b5b178d5c00b53006d3c06b4b168d1c01b4300297c00a5e01696c05a5a01695c5425600294c00a5200693c01a4e01692c05a4a01691c4a24600690c01a420168fc02a3e0168ec05a3a0168dc412360168cc02a3200257c0395b016568059570e85580095300653c0394b016528059470c8518019430164fc0793e00e4ec0593700e4cc059320124bc0492e0124b40085f01216c0585a01615c2705600214c0184f01212c0584a01611c1b04600610c0583f01a0f80483b0160dc048330160c80382f00e0b80382d00e07c0381e01206c0481900e04c038120120441101004c5701905404c570170540031401826c00e9801616c012580121240541b003868020190038600021700f05400613007044002d001315c016540038580141500d0440100d000b4f006d2c12347002d0c00a4f01a92c06a4700290c01a3f01a8ec06a370068cc0094f01652c0594700250c0193f0164ec059370064cc0592f0164ac0592a01649c0692601648c0084f00e12c0384a00e11c0c04600210c0183f00e0ec0383a00e0dc030360060cc0382f00a0b80382b00e09c0382300a0880381f0160780381d03805001c50006d000d01401610003b4e002d340e24d01491400a3d0348d40294900a5040093d01a4d405849002104058390020c40581a01a05803c5e0031741035d006d6408355006d4400b4d03cd1406a5d00a96406a5500a94400a4d01a9140095d00e56400955002544039490025040392a01a4980085d01216400855002144048490021040482a01a0980381d00e068038160120540c0140180500925c00a9400395001214005014002d4000b400100500294001610005840018d28053460069280424600e8f801a3d00a4e4029310064b4069250160e4018310160a401821016068068160031780a45a02115800c52006d680735600ed3801b4d01a93402a4901a91402a410068f406a35006534039490065140194100e4e40193100e4a80692600613404849006114018410120e4018310120a80682600e0740381a00e0580481500c05000c5f00716c1445700314c00b5f01ad6c06b57002d4c01b4f01ad2c06b47006d0c00a5f00e96c03a5700294c01a4f00e92c03a4700690c03a3f00e8ec03a3a00e8dc06a3600e8cc0095f01256c0495700254c0194f01252c0494700650c0493f0124ec0493a0124dc069360124cc0392f00e4b40392b00e4a80392700e498049250444900085f0021780385b00e1680385702c158008530021480184f0061380384b00e12803847008118018430061080383f00a0f80383b00e0e80383701a0d80383300a0c80382f00e0b80382d00e07c0481e00e07400b4f006d2f38347002d0c00a4fcd892f1924700290c01a3fc548eed42370068cc0094fb4852eaf14700250c0193faac4ee641370064ce4012f8704ade712773848c0084f73012d9f04700210c0183f66c0ed4a0370060cd2602f4080acc50272b008c8801f19006c1a01700404c0001f 16 65535 7 127 11 2047 22 4194303
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0668295165017289c416e0db026b05a4264158c141890013e08f413b08d853504d013400cc131083e20e042c3090820106080450004000 0xa30016a0f8910052800a40052a0121402c0804c5c078bc0317601aeb83550169afcd14152c82a51012bc1256404a900951012a0025382ca48094201282164e9e89b0592a7824cec178242c85852090a2121400425008460b074740d83417058220703c0e074241802a50092a012141b0a2290440346006d41b12201a40034600a50024200581009698e5169c22b01b5a6e6ac0ed380da682a490548216569a8ab0194e09292065080ca0819400327c164e40c99019310b254d04982c2d280566609c121242c210484109080060e80c1b0682e0b0440e0781c0e838405e268a40d0051800b505e48802940052002950070a0160401dae2a34454460acd41492204c5e018bac4d7529aa80b4d6068a0a96415288095e072b20254804a8809500129c1652404a1009410b274b84d82c952d126580bc0e1642c2903851070a00212804230583a5006c1e0b82c110481e0903a0e0c0152803950070a08c510f02201a30036a08c9100d2001a30052800e1002c081f344 14 16383 6 63 11 2047 19 524287
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x83360c08109fc27235c806e11b806d05b0158516005801600580150450114004f053813a50e803a00e023800e003608c452c140e90204002 0xc24d8169a2393205a60054790c8d300b6039600f2797c1b024300683c0d0201252024240394807091749702d2c442540b4a00a8f2111a5c15c072a01e4f2d82e048500d0781a0400e2801b406c2688c0d005ae00c5c0b8bc03176c9ae81b599e6aa06d4405a6d8345ae4ba0a966392a82a51ac2bc165742c9d35136aa0bc161742c1d22036a44b80a94288ae5005c016a002d01f0a22f0440149802d30062f5345a9e8ac031480dad4e3560b69c06d36692682a498848a0a9042cad3d1569829c165342c2d2e0569609c1613641ae01b508a8b003140052800a40072a012140340801a40034600e500242006810016bd24d6a39ab00b520369d18d2a21a301b420d4b50c9583525422460b47c168f42cad3c1560b294d05183c9f0593d0525c0e4a41491039210b24016169682b0584a4208c1a0f82c1e8282e090520a0882410858200703c120641c09048110d02012101f09a1e034 14 16383 6 63 11 2047 19 524287
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa202a20095999580940394009381849e84808401828382808201731e730071835bac590559005900540a5400530253004e0a36300bd50b010212020001020002 0x79044670248045a7f45601b5a7e35604b4e01b4d02a4902a4103949039410592a079260485a780567d04e0484d0183e018320482d0482a078260482566024058160481501c5001b40790347924404c5e00c5d7b35d01b597535501b5100b4d7a34507a5d02a5907a5502a510095d0095905955009510094d059450592a079260085d03859008550085104849008410483a780360481d048155115c00b5000b40730447324400c5e7645a7545600c5201b5a7435604b4e01b4d07a4d02a4907a4502a410194d0194905945019410193d059350592a079260485a720560184d03849018450184104839018310481d0481500b407015c0395000b4f01b4b6f34700b4300a4f02a4b02a4700a4301a3f02a3b02a3701a330094f0394b05947009430193f0393b05937019330292f0292b0292a0292702926029230084f0484b04847008430183f0483b04837018330282f0282b02827028230381f0481d0481b04817048150381300b4004858680546b0446703404b4e00b4d6c24d6824500a3d6b2350294906941038490384106940038406934a6834601a4a6724604a3e01a3d0293906931038390383100b4f01b4b6d34700b4300a4f07a4b07a4700a4301a3f07a3b07a3701a330094f0394b05947009430193f0393b05937019330592f0392b05927039230084f0484b0484a048476a046008430183f0483b0483a0483766036018330482f0682e0382b0482704823048220381f0381e0481b04817038130381200c5f01c5b8545700c5300b5f06b5b07b5700b5301b4f06b4b07b4701b4300a5f03a5b05a5700a5301a4f03a4b05a4701a4305a3f03a3b05a3a05a3707a3603a330095f0495b0495a0495781156009530194f0494b0494a049477c146019430493f0693e0493b0493704933049320392f0392e0492d049270492503923039220085f0085e0485b0485a048577705600853008520184f0184e0484b0484a048477104601843018420483f0283e0483d6e03c0483b0483a0483707836048356503404833028320482705826048250381f0381e0381d1301000c506326c05a684f26405a6000a5c5825401a4c4e24403968381643f15437144048682506430054240441201004958048580395803858 16 65535 7 127 11 2047 20 1048575
def cc_35_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa303a300a281939e93809301918391809101821e820080836aac680568006800630a6300620262005d0a45301ad519821901109110010f020f00029902010004 0x1c5001b409d1349d24403c5e00c5d9f35d01b599935501b5100b4d9e34506a5d02a5906a5502a510095d03959009550095103949009410393a9c1360085d0085905855008510084d058450582a068260381a038165005c00b5000b40971449724400c5e9a45a9945600c5201b5a9835603b4e01b4d06a4d02a4906a4502a410395a961560194d03949019450194103939019310184d0184905845018410183d058350582a068260381a0381600b409405c0485000b4f01b4b9334700b4300a4f02a4b02a4700a4301a3f02a3b02a3701a330094f0394b03947009430193f0393b03937019330292f0292b02927029230084f0484b05847008430183f0483b05837018330282f0282b0282a0282702826028230381f0381b0381a03817038160381300b40039588c1548f1448b13403b4e00b4d9024d8c24500a3d8f2350294906941048490484106940048408d34a8c34601a4a8b24603a3e01a3d0293906931048390483100b4f01b4b9134700b4300a4f06a4b06a4700a4301a3f06a3b06a3701a330094f0394b0394a039478e146009430193f0393b0393a039378a136019330392f0692e0392b0392703923039220084f0484b05847008430183f0483b05837018330582f0482b05827048230381f0381b0481903817038130381100c5f01c5ba945700c5300b5f06b5b06b5700b5301b4f06b4b06b4701b4300a5f03a5b03a5a03a57a525600a5301a4f03a4b03a4a03a47a024601a4303a3f06a3e03a3b03a3703a3303a320095f0095e0395b0395a039579b15600953009520194f0194e0394b0394a039479514601943019420393f0293e0393d9213c0393b0393a0393706936039358913403933029320392f0392e0392d0085f0485b05857008530184f0484b05847018430583f0483b0583a0583706836048330382b0382a0482903827038260382303821038170381605815510547002c0385800c508726c03a60049687f164831547e1448606c0486875064048600085c7a0540184c740446f03c6d0346c024730346b02404c5e00c5d8435d7f35500b4d8334502a5902a5103959039510592a079268205e0485d0084e008420483a720360482d0482a07826048256a02405816048156902402a50039501705c68024 16 65535 7 127 11 2047 20 1048575
def cc_35_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa580a2078aaf8a0188838880880180106ea36e016e006b856a036a006902688160904f23284e278126821e111d811c821c8010190f810d840c820c8000190000 0xb40be25c07a5002858b0054b8044af03400b4f01b4bbd34700b4300a4f07a4b07a4700a4301a3f07a3b07a3701a330094f0594b05947009430193f0593b05937019330592f0592d0592b0592705925059230084f0284b0284a02847b7046008430183f0283b0283a02837ae036018330282f0782e0282d0281f0381e0281b028170281302812b902401c5001b40b80240794002b4e00b4db924db024500a3db82350794900941079390093103849038410083d058350581d0581502c5e00c5dbb35d01b59b335501b5100b4dba34500a5d02a5900a5500a5102a4900a410595d0395905955039510094d059450292d059250085d04859008550085104849008410282d0282a0282604825b70240481a05816b102402a50b415c0395004850b002400b5000b40af024079400384007940b134ab034601a4aaf24602a3e01a3d0793901931079290192103839038310182d058250581d0581500c5eb545ab345600c5201b5ab235602b4e01b4d01a4d02a4901a4501a4102a3901a310594d0394905945039410193d059350292d059250184d04849018450184104839018310282d0282a0282604825ae0240481a0581600c5f01c5bbf45700c5300b5f02b5b02b5700b5301b4f02b4b02b4701b4300a5f05a5b05a5700a5301a4f05a4b05a4701a4302a3f02a3d02a3b02a3705a3502a330095f0495b04957009530194f0494b04947019430293f0293d0293b0293a029370293604935bc1340492f0492b0492a0492705926049230085f0085e0285b0285a02857b605600853008520184f0184e0284b0284a02847ad04601843018420283f0283e0283d0282f0382e0282b0282a028270582602823028220281f0481e0281d03958500549402c00c5003a68a3264a7254a2244ab16c0396899164039600095c9e1540194c981449313c91134aa06c0486090124971348f12403c5e00c5da835da335500b4da734502a5902a51a615e0395d0094e009420393a961360392d0392a06926039258e12404859048510582a0682603816058158d12402a501915c8c124048509d1448b124a445aa345601b5aa235603b4e01b4d02a4902a410395a9c156a114e0394d0193e019320392d0392a06926039258a12404849048410582a068260381605815 16 65535 7 127 11 2047 20 1048575
def cc_35_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd601a80b481628dc403840b040df82be037a06f405e01ba05308a5c0ca03920522063c147018e011a062c1450168442558480080210001c08380000e 0x9470048380152400a521bc6b807b58221aa01ed41ba4b802a5001c9c0d04d00b250dc05c024280160800d038029406c11a34c4d00146000b506c12200ad71a8688d42306a9a834c910098bc00c5d6d1aeb3cd540169ad93450052f00a964014a400a51005280029380f49200a420052081e8e9ae46cd615e014ac81e548052a202950004a50025180f274d2136024970124b4070b20385103c168b40940b032058110149800a940052a003850669223245100346001b5066922328d1194460cb3506492200a931a08b4cf45600dad338d580969c01b4d03d2d3309580349c02a4900d210069040348001a3e03d1c8068c8034620795a640ab31c5380529207942014a080a5000327401936024970124b4070920384103c168840940b032058110062f80716e008ae00c53005af802d780f6b607b5a03dabbe8d58016a600b5200da7806d380f69607b4a03da3bc0d180368601b420052f80a96c0f4b407a577512b00294c0349e02a4b03d2501e91dc648c01a430251f8128f80947a0095f02cadb7c55c012a60194f02ca5b6c51c032860793f03c9e8164ec07272079372089a8164cc072620292f02c958164a40d24e0292302c9080217c090b60785a03c2bb44158010a60184f0242581e1280f08ec604600c2180a0fc0507c0283d0141780a0b809056048290141180a08809042bc02002c0f81a07809036058170240981a0497c2b8c40545f12e308150018a0c336c015b03045b0092c0bd1346003600a1a1660c8028600042e2e815003098b2044 15 32767 7 127 11 2047 21 2097151
def cc_35_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a1264199026018452100840210084020047c11ec17b01e816651941630988160097c13d88f01390cdc23604d02330446211003c20d0800d 0x1c5001b40e6234cd03400b5c00c5c07c5e00c5dff35d01b59f535501b5100b4dfe345fd25e07a5d07a3ae5236fc15d039594715503951fb05e0785d0783acc036f825cf715c03950f605c00b5000b40ed244d804400a4c00b4c00c5ef945af545600c5201b5af435607b4e01b4d07a5aec256f324e07a4df214d0394944145039410785ad7056f104e0784d04840ed234c903400a3000b50ed24404c5c02c5e00c5def35de835500b4dee34500a5e04a5900a5200a5100a5000a4e07a4900a4200a4107a3aec23603959039510792d43125eb05e048590785204851048500084a008460783ac80360282e0282d0681e068120483004a500395004850e6244d304401a3001b50e624404b4ce945ae845601b5ae735602b4e01b4d07a5ae525601a4e04a4901a4201a4101a4001a3e07a3901a3201a3103949039410792d421250785ad2056e404e048490784204841048400183a018360282e0282d0681e0681204a480484802a5802958e236c07b684736407b60e126c02a60039383c13405928e006c04860058200681c 14 16383 6 63 11 2047 20 1048575
def cc_35_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa301a104a002a00093999380920392009181829e82808201808380808001711e71006f8359ac570557005700520a5200510251004c0a343009d5090100120000 0x41c050054a0039506102e4180522e089050148f22d475158036b51c356025a7006d340549202a4101ca480e5040b25a059250242d45815a3609c0484d00c1f0060c80f04c048250240e8120680b02c048158200a00714003681170348b922013178018bb1935d00dacc4cd54036a200b4d8c1a2802974014b207a55005288029340f48a0595d01cac816554072a20592d02c92802174050b20085500428812124010820483a8b01b0120b40904af825c005a8002d0222089112440062f45116a268ac00c5200dad448d580969c01b4d00d268069240f48a01a4100d1e81e8d40b29a0394902ca280e5040b25a059250242d4401580309a0284900c22806104090720183102416812094016810e25c01528002d3c036970d347005a180293c0549606a47005218068fc0547606a3700d1980253c0729603947004a18064fc072760393700c9980a4bc0725a0392b01c9380e494052460084f0242581211c010860183f0241d8120dc030660282f024168120ac0904e048250141180e07c070360381701409802d00090b106054848224140d00969c00b4d85126c189140147b09235014a480a5040709205841014a00161020e6950634600d254149180947c01a3d0149c80a4c40707205831005a7806d2e1668e00b430052780a92c0f48e00a4300d1f80a8ec0f46e01a33004a781652c0b28e0094300c9f8164ec0b26e01933014978164ac0b24e029230042781212c09094048478402300210c0307e0483b0241d0120de0806c018330141780a0b809056048270141180a0880903e0581e0140d81205c09026048120062f80716e468ae00c53005af80ad6c0f6ae00b5300da780ad2c0f68e01b430052f81696c0b4ae00a5300d2781692c0b48e01a430151f8168f40b47605a3702d1a80a8cc012be0495b024ad01255e3e2ac0095300ca781252c09294049478d0a300650c0527e0293e0249e8124dc0926a02933014990124bc0b25c0492b0249381248c092440085f0042f01216c090b4048578a82b00214c010a40184f00c2701212c09094048478782300610c030840483703c1b0120d40905e0382e02416c300b0090560482a024138160980904b030240241180e0880503e0281e0140eaf8080018a10136c03db43d4d900f6c000b5c7f1aa006d31e868802a68741323b8951ce48804868678323641519c088bd020 16 65535 7 127 11 2047 21 2097151
def cc_35_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa219a200a083a080a001911e910090818f038f008e817f9e7f807e03682c658565806580608a60805f825f805a8a42b01855170216810e110d810c820c800019 0x14245aa0a2b006d6a806ac02b4e00da680a96a744ad3f24e015268068f8034640394901ca080a4b4052540292603492ca049009092048410141301e0940d0340681600e28006d02764693b2440162f0031767a6ba01b599b9aa806d440169b3c3450052e80a964014aa00a5101524802904054753a236034ae80e5640d2aa039510042e8021640f0aa008510042681e11405054028260340d01a059ec0b800b50005a04d49126a48800c5e9c22d4dd158018a401b5a9b1ab00ad380369a02a5a9a12b0069340549201a4500d2080a8e4034620694d01ca481a514072820184d00c2481e114030820183d03c1a80a0a80504c0681a0340b002d02640b804850005a7806d2e6268e00b430052780a92c0548e00a4300d1f80a8ec0546e01a33004a780e52c0728e0094300c9f80e4ec0726e019330149780a4ac0524e029230042781212c0b08e0084300c1f8120ec0b06e018330141780a0ac05054028270141300a08c0703e0381b01c0d00e05c0702c03813005a000a562542a92d1449489a00ad380169b2e24d951228028f65a46a0394902ca08121240908205940024204acd2a5468c01a4a9492300a8f80347a0393902c988120e40906200b4f00da5cbcd1c0168600a4f0352581a91c0148601a3f0351d81a8dc034660094f014a580a5280528f2c146004a18064fc052760293a0149bca04d8032660292f02c9700a4ac0524e029230149100213c0909607847004218060fc090760783700c1981a0bc09056068270241180a07c05036048190140b80a04c0502200c5f00e2dd1d15c018a600b5f015ad80ad68056af43356005a9806d3c0569602b4a015a3cf8d180368600a5f0052f00a96c054b402a579c92b00294c014a401a4f00d2700a92c0549402a479992300690c0348402a3f0151f00a8f4012be0595b034ab80254c0329e0594b034a380650c0527e0293b02c9c80a4dc05266029310149780a4b4052560292a01c94cc04a00524e0292603492c9c49005246029210042f81216c0f0ae0085300c2781212c0f08e018430141d80a0e809072028370141b00a0cc05062028270141301e0940b03e0481b0340d01605c0d02c048137c02a4380b0050b000c50929b600ad80092d11d164908aa470512480d80486889832012180010b91805400c264481121a0590b0248500a4440d21202804c5e0062ec88d763a6aa00b4d909a280a964054a20395901ca88164b40b24b2005e0242e802138010840483a8801b01e0980904a0481d0240d0160580902b08014 16 65535 7 127 11 2047 21 2097151
def cc_35_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xf705d437a806a16d303a407382608dc0037e06a8ad500a9035202a00d400a7034e02980c41e37a26c04d011191220240088000399060204100010000 0x2a380149c580d700d6b044354035a857c970054a15e15c01ca8016480090702103402c1401e060018bc00c52005ad002d580969c01b4d03d2681e9140b29a059450042b012156b809c0484d00c1f0120e403064018310241501e0980903405816005ae002d20038a000b50005a0012160018d801c6800632003182b48b000c50ac9b6006d82b06a804858004280120e00306004a38025a4006d380969201b4200da08029380949200a42005208028f80347200a32005188028c2a627acd135a8896b604969e07a23035a68168bc096a64a951344a792a534d10098bc00c5d005af006d64016a400b51005a8002d3aac69200b42005a0d54978034b201a5200d288029340149400a4600d22d509100947c01a3da90aeb30556a027ad7135a702e8881569807a2e0350062f80317b348b79745ac9a2be05158018a600c52005af806d6c036b401b57bd9ab002d4c0369e04b4e00da680297c0f4b77625700529dd493ee049a07a4b01524db891de048a07a43015208068fc0347601a3700d1980257c0b2b769157004a9da053ec629a0594b01ca4d8451c9428a0594301ca08064fc032760193700c9981e4bc0b2575d12702c9180217c090b75b05aab82bd2c158010a60184f00c270061340307e0183e00c1d8120e4030660183200c1881e0bc090571a02a03c13b18098090460581f0240d9f00680b02e1b0160240980a961ec2a9320180062800ada2826c945354a01a25249b0054d13726401530002972784a801a4c9b1224c44a25e2494806c024304b84926a4692d1240162f0031768c6bb41355005a6d14d16884bc02a5d00527002908054753423601cac80e5440525a0292a0149301a49658248048590242880a0980f04a0681a0340b4ac491884b803950950920121427648929124 15 32767 7 127 11 2047 21 2097151
def cc_35_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002c00ad0e2a38a02184830dfc47529bc66c0db006b05a814c792c146151804210fc33b10c4a2b18a0328009c1260421e07040850200002 0xc225f8092fa02801c5e0062e802d78096b200b52005a8802d400169d80349005a1002d040168000a4dbb922dd08f5e846a0094db50a2d9c4f49c26b7f05e0242cdf0148090a20084d0042500211ab008b5404400c1f0060f638054ce0263f00d09005af08a800a3400c1a32c0900146801834650125e0d01da468cd044648125e91b2e68d0f5464bca305dcd5005490ec244024343301919004802b5c03d2c3cc950030780183063812002d0001499510440052e00a0c0038b574456005af5ccd6ae46ac00b5200da7006d280368c01b420052f0029480349401a467991b01e8d6c027a03939b889a80e4c40f25b5f12503c2d5401580307a0283900c1a8060c40f05a07825005a400b1700f6b8f324c03d205bc172d68a80093400c1a08005001268018340f80a5acd007c268230440f00a5b51b2cc8d04f464b62305a8d50072903d144024340881903a02803b5c02cac13055003078018300e00a002d00012994d044004ae00e100038b567456005af598d6aca6ac00b5200da7006d280368c01b42b011e80a8e6c846a02a31004af00254803294019462609b0164d40b2555e12602c2d5301580307a0383900c1a8060c40b03a05815005a400f1700b6b84c14c02ca05881700747003938 14 16383 6 63 11 2047 21 2097151
def cc_35_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xde01905ab0e2ecf5412a8015001d1a3a007400e4098092f025c04ac195802b004e109c01380240648009001200200840008000e831d0006680410001 0x98bc00c5d00dac806d440169a01b4503d2e81e9540b2ba05955cf02f0121740109c04849004210021040306c048350241501e09809034058160262f003174016ba00b5900daa802d440169a01b4503d2e80a9640f4aa02a5102cae80e5640b2aa039510042e806164010aa00851024248021040307a048350241501e09809034058160062f80716c038ae00c53005af81ed6c0f6ae00b5300da7806d2c0368e01b430052f81696c0b4ae00a5300d2780692c0348e01a4302d1f8168ec0b46e05a33004af81256c092b404957ce8ab00254c0329e0194e00ca680651c0928a0194300ca10124fc092760493a0249b81e4d8092660492f024958124a80924e059260249180217c010bc0485b0242d01215f380ac008530042900611c0308c048450241f80a0f8090760483a0241b81e0d809066028320241780e0b8090560482a02413816098090460382200c0f8060780303a00d6cc92b2601190016b804b48005a055819003078008300062e807154016ad92355005a7006d280168c00b42b991e80a8e73246a02a31b309e80e4e73026a039310042ed681540307a008390041a8020c63c054d00264000d098058016b000c6cc922c003142b26d99626c03d306545b00b2c19406c005ae002d70058b98c15cc38a83e0973162b806950c282e00f173182b98b150c392e01a940a22b98405c0062e614543080a19245e0062ee44d78036bb9025ec792ee38970054b2f5255c692900a944054a18a15ec48aee20570072b24f155c30a900e544072a18305ec102ec740a99e04c7f01a1280b002d300307801b4c 15 32767 7 127 11 2047 21 2097151
def cc_35_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xea47c81b841f001df03827b000dd85bb017602dc25a03b0094c2a8034e839c033605f4f3e01770aee01dc039847006d81188531006004bc094468051 0x1c5e0262c807148038a201c50005af002d778669c01b4900da1006d0403681bc24d7f1228068f76446baf14d2c0a28064f74a26bc205e0242cefc148090a20084e004268060f40307401836ac01ad500d242054d90264180d0c0058058d807a687e93200213001080d602400da00068f2a606801a5c01420003178018b400c5600629002d77786abb634d00da4eecd140368200a5a0052b3f49180f48a01a3e00d1968c53407293ba14501ca081e4b74424a0084d01424802114010820783aa901b01e0b40f04a00c58016b601f1b1fa4b807a50dc0366cd15003468008346a8120068d001068d4024d99a0398911b0068d3024db2366d51a1ea8c9b4460d91aa00a9a1ca4c8048486b822348090078d8059682b0b2002130010802c01400da00064f29e0680195c01c28003178018b400c5600629002d775e6aba934d00da4eb8d1403683a324d01524eb4914054820095a004ab1585180b28a0193e00c990164ab4224c0084d01c24802114010820583aa701b0160740b02a00c5801eb60171b0ac2b805950d583669915003268008341580a0064d0010682a014d31a00d85105e06829014d4a366a11a09e8c9a7460d29aa00e5a06a2c804848170220a005007490039480152400a523466d806b68239b201ad83444d802a60d08b600e5800b240048381681a0160a00f03000c5f0262f003177966bfc835d00dad806d67886af8135500da9806d440169e00b4d005a5802d1f7c68a00b43de92fee49740f4b602a59db92bbe89540f4a602a510052780292c0148e00a4300d1f81e8ef6246e01a33d80afeb05740b2b603959d50ab9505540b2a603951004a780252c0128e0094300c9f8164ef4826e0193303c978164af4024e059230042f802178010ba0084f0042700212c0909200843004210021040307e0483bce81d55c0de9606c0183303c178120ae3e054078276881301208c0b03e0481b4080d01605c4e02c04813 15 32767 7 127 11 2047 21 2097151
def cc_35_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1afb101af83af80af01a71095a39501950092859103910090028f81879076234f4e411c19cf150915001500081a080008000781030902020181018001800003 0x169e01b4bef9a3802d0c0149e06a4b0352380290c0347e06a3b0351b8068cc0129e0294b014a500a51fb228c0094300c9f80a4ec0527402937e809b0064cc0525e0692e0149680213c0b09605847004218060fc0b0760583700c198160bc0b05a0582b02c138160940b0460281f0140d8120640502e0281301408f6c490038a001b40ed09201a5000569c00b4ded926f489140147bda235034a48025040d27200931024248121040107a0583502c0e816054058bc00c5dee9ae806d67aa6aa01b51005a6f70d14014ba02a590052a8029440549200a41004ae80e564012aa0095101ca48025040525a0292a0149300e497b22480585d0242c816154090a20084d02c2280a0b40b04a0381d02c0af4c490054a003950e9092758170090a000b50005a07444900d28004840034a074cd2ba468c01a4ae892300a8f80347a0693900c9881a4a40324204839024188060b40b04a0581d02c0a80317bae8b5d545600629006d6ba86ac02b4e00da68069340549201a4500d2080a8e4034620194d01ca4806514032820393900c9880a4b4052540292601c92f404900b09a0484902c228121040307a05835014168160940703a058150062f80716fc28ae00c53005af80ad6c056ae00b5300da780ad2c0568e01b430052f80e96c074ae00a5300d2780e92c0748e01a430151f80a8f40547602a3a0151b80a8d80746bde234004af802578052b60295a014abf60558012a60095200ca7806538052960294a014a3f3c51803286019420149f80a4f80527a0292f01c9700a4b4010be0585b02c2b80214c0309e0584b02c2380610c0507e0283d0141d80a0dc0b06a0283301c1780e0b4070560382702c1280e08c0503e0281d0140d8120640502e058150140980a044018bc00c5a0062b003148016b400b56025a7006d340f49a02a4903d2280a9040b29a0394902ca280e504010ba0485500c268021240108a008410241c8060c409054078260240d016058018be00c5b0062b80314c016be00b5b005ab802d4c0369e07b4b03da3806d0c014be00a5b0052b80294c0349e05a4b02d2380690c0b47e05a3b02d1b8168cc012be0095e004ae80255c092aa00953004a900653c092960494a024a3d6c518032860493f0249d8124e80926e07936024998124bc092560492a0249381649809246008570042b0121540309e0184e024258121280908fcd04600c218061080907e0283e0241d8120e80906e078360241980a0c80905e0382e024158120a80904e058260241180e0880103e0081e0040e8071b0098b000c5000db4644d93866a80084c004205540d0018bc00c5a0062b003148016b400b56c89a3006d176c49a02a49e512280a9075229a03949e48a280e5040109a01849004228021040307b590359101536809908034310160062c0075b2b48d99135c00da871c9b00f4c1c616c02cb07141b0036980083c005260020d382049c0014 16 65535 7 127 11 2047 21 2097151
def cc_35_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xee03988b2c0e482c8038c0b140e201c40186070414fa29e03360e6414c0196052a065404a0192052205bd10cd619002e085c00a8215000e381c00007 0x3b4c80d16a02456006d6a0135600ad3801b4d01a969ff25600693803a4900690801a4100690001a3e01a8e401a320068c40695a7d0559fe14e00e5240694200e504039400064e80193600a4b80292d0121240484101a0b44202501e0640681100a501fa2347d44d000a30002d41fa24400ad71f63447d88c1f73507d491003c5e003175fc35d7c4d5400b4d7ecd1400a5e00a96400a5200294400a5000293806a4900290800a4101a8e9f92367e05780295901a5480295100a5400094a0025180693a7d04d80392e00e4b4048590121440682d0f0094058190160440293000a94002950012141ef2447ac51001a30006d41ef2447b0d11ec2307b4d41eb24400a931f245a7c515801b5a7c0d5803b4e006d3406a5a7b895801a4e00a92401a4200690401a400068f806a390068c801a3101a569ea1567a45380294901a5080294100a5000193a0064d80392e00e4b4048490121040682d0d00940581901604400c5f00716e1a45700314c00b5f002d7806b5b01ad6806b57850d5800b53002d4801b4f006d3806b4b01ad2806b47828d1801b43006d0800a5f00a96c06a5a01a95e0425600294c01a4f00a92c06a4a01a91dfd24600690c03a3f00e8f803a3d00257c0395b01a568069577cc5580095300653c0394b01a528069477a05180194300a4fc0293e00a4f40292f00a4b80392b00e4a40292300a488039217784800085f01616da005700214c0184f01612d5d04700610c0683f01a0f40583b0120e4068371040d4058330120c40282f0160ac0582901a09c028230160840381f01606c0781901605c0381301a045e025c798551e025c79055000c50794db002b6078c9b003a6077c8d1e216c00a5a1d516400a5800095c7705500194c75051000b4078097006a5000a561d2154768511d1134 15 32767 7 127 11 2047 22 4194303
def cc_35_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x810a69303ed53e01351235003304328132013200281428002800280028002604240423812301230019141881178217011602158104a204010283018201010002 0x884d2a2034600692a1f24600e8f801a3d00a4e4029310120e405831002d3c01b4b894d1c00b4300293c02a4b01a91c00a430068fc02a3b01a8dc01a3300253c0394b00e52803947888518009430064fc0393b00e4e8039378784d80193300a4bc0292e00e4ac0392700a48c0292200213c0584b01611c008430060fc0583b0160dc0183300a0bc0582b01609c0282300a07c0381b0160640381700e04c0381100317c01c5b8f515c00c53002d7c02b5b01ad5c00b53006d3c02b4b01ad1c01b4300297c03a5b00e96803a578e495800a5300693c03a4b00e92803a478d091801a4300a8fc02a3e00e8f403a3700e8d402a3300a8c80095f0025780395b00e568039578bc558009530025480194f0065380394b00e528039478a4518019430065080393701a4d80393500a4bc0292e00a4b40085f01616c0585700214c0184f01612c0584700610c0283f0160f40583b0160dc0583500a0cc0382f00e0ac0582900e09c0382300e0840381f00e0740381b00e068048198980600381700e058058158740500381300e045e01200031421b36c01ada20f36401ad8000b5c860d5001b4c838d1002a6880899208254804910039687c4591fb1547c0511df12000714001b408008d1ef134002d7000c5c01b17800c5d864d7401b5983cd5401b51002d361834585c97806a5d01a8e9ff2368585780695d01a4e9ee1368541740485911c154048518489721115c84017004850002d4000b4081c911fa14400293000b4c00317a1345a83d15800c52006d6a0e35601ad3801b4d01a96a0625683493806a4d01a569f91568305380694d82c134048491101140484100e502072347ac4d000a30002d420724400f17002c5e0031760935d808d5400b4d820d1400a5e00e96400a5200294400a5000293806a4900290800a4101a8ea062368145780395901a5480395100e5400094a0025180693a7a84d80292e00a4b4048590121440682d10c0940781901a0440393000e94003950012142002447d451001a30006d4200244 16 65535 7 127 11 2047 22 4194303
def cc_35_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd207051c006f82be02959a4068049e0a7808566140820e08081058de63018815f0d7c05e0501e4000f4311b03050c0030002280800008000 0x29580031423f36c00ad8003a688dc9923b2548d89123e16c00e5a22d16400e5800095c8c85500194c8b051227018894052240148ac4d22301400f17800c5d8f0d7637355002d363b34500a96402a518e85780395d0025380094200e4ea2a13601a49803925012164048510160b40582500e0740381a00e058058158880522101400a941e415c012142200148c45121f0148e116a37456006d6a3635600ed3801b4d00a92402a4100e56a301568d45380394d0064f80193201a49803925012124048410160b40582500e0740381a00e0580581587805001c50006d02311348c491003c5e0031763335d006d662d355006d4400b4d8c8d1400a5d00296406a5500294400a4d01a9140095d00a56400955002544039490025040393a8c04d80392d00e4940585d012164058550121440582d0160961225c002d4000b408ac5122b24400317a2e45a8b515800c52006d6a2c35600ed3801b4d00693401a4901a91401a410068f406a3500e56a2a156006534029490065140194100e4e40193100e4b40392501613404849016114048410160b405825002d022825c00a94000b4f006d2e27347002d0c00a4f00a92c06a4700290c01a3f00a8ec06a370068cc0094f00e52c0394700250c0193f00e4ec039370064cc0292f00e4b40392b00e49c0392500a48c0084f01212c0484700210c0183f0120ec048370060cc0282f0120b40482b01209c0482500a08c0381f00e06c0381700a04c00b4000e5622015488c5121f13400ed3800b4d890936202450028f62323500a524029410121240584100a50005840 14 16383 6 63 11 2047 22 4194303
def cc_35_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7809b199a819884978297808b198b008983898089017a1e7a007981780378007781689e68806703512c4e854e804e80498a498048824880438a2bb001550002 0x2c5e0031766035d96cd5400b4d97cd165e25e00a97400a4e00290802a3a9388d80395900e5440292601a494048590121440282d00a0a80282601e0964602401a07407815914091e625c00e540048509100925524490c0925c45a96d15801b5a968d5802b4e006d3402a5a95095a5924e00a93401a3e0068c80394900e5040292601a494048490121040282d00a0a80282601e0964202401a0740781500714001b409548d25524400b17800c5d95cd7401b59944d5401b51002d365634500297402a5900295400a5100a92400a4100a8ea542360025740095901a554009510025340694500a4a80292601e1740485901e1540485101a0740781584457000b50002d024f24493c91000c5e94916a5145600314801b5a940d5802b4e006d3402a5a93895801a4d00a92401a4500690402a390068c40194d006524069450065040193d01a4d40292a00a4980784d012124078450121040681d01e05400b4093057003950002d3c01b4b92cd1c00b4300293c02a4b00a91c00a430068fc02a3b00a8dc01a3300253c0394b01651c009430064fc0393b0164dc0193300a4bc0292b00a4a80292700a4980292300213c0484b01211c008430060fc0483b0120dc0183300a0bc0282b00a09c0282300e07c0481d01206c0481701205403813002d0002a589109524724490c8d002b4e002d364824d91091400a3d91c8d4049490165040384900e1040594000e1024534a910d1801a4a90c91802a3e0068f4049390164c40383900e0c400b4f006d2e49347002d0c00a4f00a92c02a4a00a91e4624600290c01a3f00a8ec02a3a00a8de422360068cc0094f01e52c0794700250c0193f01e4ec079370064cc0292f00a4ac0592900a49c0292300a4840084f00e12c0684700210c0183f00e0ec068370060cc0282f00a0ac0382900a09c0282300a0840681f00e06c0681700e04c00c5f00716e6145700314c00b5f00ad6c02b5a00ad5e5d356002d4c01b4f00ad2c02b4a00ad1e58346006d0c00a5f00297802a5b00a96802a5794c95800a5300294801a4f00693802a4b00a92802a4793491801a4300690802a3f00a8f802a3d00257c0395b01a55c0095300653c0394b01a51c0194300a4ec0293a00e4e40293700a4d80293300a4c40292700a4980692500217c0585b01e15c0085300613c0584b01e11c0184300a0fc0283b0160e40283700a0cc0283100a0bc0282d00a0ac0282a0120a64a02800a09c0282601e0964102400a08c0282100e07c0681d01606c0581701e0540381384855228018 16 65535 7 127 11 2047 22 4194303
def cc_35_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf90bf2038cb7101e103ba13406e781ce037256e405c01b8016e06dc05b01983d241a440c7038d031a02300b71e6d02d0145e88b01140406440808002 0xb17006b5c83493006a409fc57000c5e00314800b5a002d5803b4e006d3406a4d01a9140095600e5567d14e00e5340193e00e4e4019320064c40392a01a4980584d0161140381d01605400b5c002d2001c50002d4000b4000e56000c6c0071a000c640031827b4580031427a36c006d827935400e5600095000e4e00193000e8e003b48006d3803b49006d0801b4100293803a4900290800a410028f801a390028c800a310028c27413d7bc4d67212d7e84967003d0d80d66902d0f8096742549c8d127024400f17800c5d002d7801b59002d4800b51002d4000b4e9dcd2400b42002d067625e00696401a5200694400a4d00292800a460069167524400e8f801a3d9cc575ee1559c44f5f91359bc174350559a00f43d0350131700194c0065000585812c1503301400217000b409a45100084c00e50269244003179a845a9b115800c52006d6a6b356006d3401b49006d1401b4137893402a499a891402a4101656a6815600653403949006514019410021780085212c118058450060e8018360160a8dc0260160680581600293004c5c016d726615c12c1300584000317c00c5eaa916ea745aa8d15e9145600314c00c52002d7c01b5b006d6801b57a2cd5800b53006d3c03b4e006d3400a5f01a96e8625700294e8524fa0093406a4b00a9267e24782891406a4300a90401a3f0068ec01a370068cc0095f00e56e7c15a9e055e6e15600254c0194f0065380194d0064fc0193e0064ec039390064cc019320064c40692f00e4ae3412a01a49de812600e48c0085f01616da405700214e6d04f99c1340584b01212665047128114058430121040183f0060ec018370060cc0682f0160acdb02701608c0381f2800740581b01605c3201500e04c02a588445524c01800314002b6896cd925f354968d126326c00a9a25126400a98000a5c95895001a4c9409126216c00e5824b0289240924802493c8d247024 15 32767 7 127 11 2047 22 4194303
def cc_35_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x90023048c0224389022408902183860218086021808211a1a66099416501940620cfe33f00ec4380cd042a28906210c84020047c10178001 0x8489729c15ca60170078500031729c150a4c14004c5ca6457298150a5097007a50a4c5705005ca8917800c5da84d7801b5da8097a9f25da7897002a5983c9569d25200a94402a50a6c57a9a15d8dc4a9f1126a5c17a9605da541700485913c156920520121440485028c07438015002d300193c006d3001944a384928d01400717800c5d002d7803b59002d4800b51002d4000b4ea40d2400b42002d0400b4000293687245a108f60e235a3c57803959a30548039510025340094a00251a791459d45100193e0064f63612a7c04980084d6941166b03d1380d4a201d0dc056884540028d0019347b449000a340064d1ec124a20d02072347bc511eb124a291b28346883d19289460a1cd5002a48818910039687b8591ea12400ad7006a588349500193c0064c1e9124002d0000a4c9c851000a5c00a4c001c5aa1115800b5ea0cd6a82356002d4801b4e006d2801b46006d0800a5e00294801a4a00691a0d23601a8d40695a9c45580193d00a4e4019350064c40692d01a494de03d0120e6810350120c40682d37409400b48 14 16383 6 63 11 2047 22 4194303
def cc_35_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa681a405a400a400a204a0839e84998a9686960194839401851e8481820559d159804e96409c194f148914801480079a07800701070002890201018100030000 0x316002d6c01b1b21725c01a942be16cae515001a340024d1f71240068d0009347d8492b9340800911fa1347d4492bc46caed1a20f464ae9182b835400a9a1ff26400e521f91447d049004d6c002570009500161a0550640ec0500185c006d02701340060f00395000317400c5900315400c515b4d7401b59ad4d5401b51002d36b434538897402a59acc95402a5100257403959002554009510164ea6f13615415805855002128008460060f8018320160a8e002601606805816002d7004d6c0171b2b116c1541700585000317c03c5e003176d135fb38d7401b5b006d66ca357a44d5401b53006d4400b4f002d3400b4b002d1ec4345002d0ec325fafc97406a5b00a966bd25785095406a5300a94400a4f00292c00a4700290c01a3f01a8eeb72370068cc0095f0025780095d00253c0094e00252c0394900250c009420025040193f00e4eead13a9e04de6e1360064cc0692f00e4ae3912a01a49df312600e48eb605fac81740585b012166b0057150154058530121440084f00212c0084700210c0183f0160ed690370060cc0682f0160acdf02701608c0381f2940740581b01605c3a01500e04c03c5e00317401b59006d4400b4d006d1406a5d01a956ae15e00e5740094e00e524009420025040193600e4d40392a01a4980585d0161540381d01605403c5e00317400b5d002d6401b55002d4400b4d006d1406a5d00a96406a5500a9440095d00656400955002544039490025040193d00e4d40392a01a4980585d012164058550121440381d01605400c5f00716c01c5700314c00b5f01ad6c06b57002d4c01b4f006d2c01b47006d0c00a5f00e96c03a5a00e95ead25600294c01a4f00693801a4d00691c03a4500690c01a4200e8fc03a3b00e8e803a3701a8d803a3300257c0095e00e56c0395a00e55eac15600254c0095200651c0194600e5140393f00a4f80393b00e4e80393701a4d80393300a4c80192f0064b80192d00217c0585b01615c0085300613c0184b00611c018430160fc0583b0160dc0583300e0bc0382d00e0ac038270160940382300e07c0381d00e06c0481900e05c0581500e04c038110035b2a2564a4119000b5c00ed2000b409dc5900193c0024c000c5d00715400b56a88d5400b4e006d2800b46002d0a8323d00a8e6a923500a8c40095d9ec5540193d0024e4009350024c63812a7c8499a803d0120e6a80350120c4a401d0e405400b580031b2a24580031427a36ca989b006a60a945b2a406c01618000b5c002d7002c5ca6417294050 16 65535 7 127 11 2047 22 4194303
def cc_35_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb585b286b201b083b080b001af81a09ea0019d857551671c3fcf3b093b003b002e1a2e002d812d8029092802278127802780260314a3118610030f810f01001e 0xf17006b5cb7c9720c14c01a50004c5c00693001a4001e160f10543900900085c002d02da244002132da24400a90000c5e6d516adc45600314801b5ab6cd5801b4d006d2401b45006d0407a5ab6495801a4d00a92401a450069045d14d00e526d814500e5040085e002148f104601e1140183a0060d80782a01e0980781a16c05800a4c01317007b5cb58970f104c01e10000c5f00317b1445bc4516b0d457bed15800c5300314800b5f006d6c01b5a006d5ef5356002d4c01b4f00ad3801b4d00297c02a5bbcc96aef257b9c95800a5300693c01a4e00693401a3f0068f801a3b00a8e401a330068c801a3100257c0695badc55c00953b9853ee014d01a52c03949b7851e0a14501a50c039410064fc0193b0064dc0193300a4be5812d01a4ac069277f44940292300217c0785b6c415c00853b7413ed704d01e12c04849b5411cf004501e10c048410060fc0183b0060dc0183300a0bd3e02d01e0ac0782738c0940282301a07c0781b16805c0681300317800c5a00315800c52002d6800b5600ed3801b4d01a93402a4901a91402a4100257403955006534009490025140094100e4e40193100e4a806926016134048490161140484100e0740581500317c00c5b00315c00c53002d7c00b5b002d5c00b53006d3c06b4b01ad1c01b4300297c00a5e00297400a5700e95400a5300294801a4f00e92c03a4a00e91e7c24600690c03a3f00e8ec03a3a00e8dc06a3600e8cc009570025580395500653c0194e00e52c0394a00e51ed314600650c0194200e4fc0293e00e4ec0393a00e4dc0693600e4cc029320024bc0092e0024b40085f00216c0085700214c0184f01612c0584700610c0583f0160ec058370160cc0382f00e0b40382b00e09c0582500e08c0381f00e0740381b012064038170160540381300e04401c6c00f16000c50006da2a1364b24d500094c0025027613400317800c5a00315800c52002d6800b56a84d1801b45af093402a49b4091402a4100253401949002514009410064f67a1358f04a9fc1265b413404849b3c114048412a00744001500316001d6c9ed1b2a135c006d42cd26c01a982cc16cb2c1b005860006d300093c00293000934b1c492c601400717803c5900714801c5100714000b5e002d76c934e006d2401b42006d0401b40b08936182450068f6b8235b2057803959b14548039510025380094d0064f40193a0064da791359d44d23b12a7ec49ab404d1601140183d5a80d4a701d0fc05402c6c01a9a217264002530009407e049001b400068f2741340069700294000317800c5a00315800c52002d76c2355af0d3401b49b04d1401b4100296800a5685c91806a450068f801a32002534029490025140094101a4ea7313601a4b40692538813404849b001140484101a0b4e1025 16 65535 7 127 11 2047 22 4194303
def cc_35_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd203480ce12d1ab20ac41b102c40ae0e2e38b01d567405cc16f1188d61058014b552c04a052804904ade2518901210c84020047c10178001 0xbf8972fd15c016540f605cc3117800c5dc2cd7801b5dc2897b0925dc2057b0715dc185700395983c5570415200e5440395096c4b602125c0417b0005dbfc170048593d4156fc052012144048505040b4e8025002d3001a3c006d3001a44be0492f702400717800c5d002d7802b59002d4800b51002d4000b4ebe8d2400b42002d0400b40be497802a59bd894802a5100293400a4a00291af0245bb091001a3e0068f40094dae0516e413d8384d65a12d8044940084d6c8116db03d3d00d54002d39c09400c5e00314800b5a002d5802b4e006d3400a5600a956f424e00a93401a3e00a8e401a320068c40694d01a5140292d01a4940784d01e1140282d01e09400b5c002d2001c50002d4000b4000a96000c6c0071a000c64003182f2458003142f136c006d82f035400a96000a5000a8e001a3000a8e002b48006d3802b49006d0801b4100293802a4900290800a410028f801a390028c800a310028c2eb13d8004d6e312d81c496e903d3980d6da02d3b4096eb244ba491002c5e00317400b5e006d6400b52002d4400b50002d3aee349002d0800b41bb497801a5900694801a5100293400a4a00291801a45bb091002a3e0068f6ea15d7fc556e213d8184d6e805d394156d903d3b00d403c5c00693001a4001a5620c1547f84900095c002d02e3244002532e324400a90000c5eaed16ae545600314801b5ab90d5801b4d006d2401b45006d0406a5ab8895801a4d00a92401a450069040095e00254a0c14601a5140193a0064d80692a01a4985d04d012126e10450121040681d17005400a4c 14 16383 6 63 11 2047 22 4194303
def cc_35_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x998399018a1e898187055ed15e805396459c1e4f1989198019800c9a0c010c000c00078907010681050305000383038003800380018401800180000300000000 0x6d02e92340060f002a5000317400c5900315400c515e8d7401b59c7cd5401b51002d371e34500297402a5900295400a5101e8eae823618457403959c74554039513ec15807855002128008460060f80183201e0a80782601e0685f016002d7004d6c01f1b31b26c3ec1700785000317c02c5e0031773535fcc8d7401b5b006d672e357becd5401b53006d4400b4f002d3400b4b002d1f28345002d0c00a5f00297800a5d00293c00a4e00292c02a4900290c00a4200290401a3f00a8ef1723abbc8dee72360068cf2715fc8c5740695b00e567211578505540695300e5440094f00252c0094700250c0193f01a4ee861370064cc0292f9744b40692b01a49e0412500a48f2005fc701740785b0121671a0573e8154078530121440084f00212c0084700210c0183f01e0ed760370060cc0282f50c0b40782b01e09cea02500a08c0681f01e06c5e01701a04c02c5e00317401b59006d4400b4d006d171825e00a97400a4e00a92400a4200290401a3600a8d40695d01a5540292d01a4940785d01e1540282d01e09402c5e00317400b5d002d6401b55002d4400b4d006d1400a5d00696400a5500294402a4900290401a3d00a8d40695d00e5640695500e5440292d01a4940785d012164078550121440282d01e09400c5f00716c01c5700314c00b5f00ad6c02b5a00ad5f17356002d4c01b4f006d3801b4d006d1c02b45006d0c01b4200297c00a5e00a96c02a5a00a95f1625600294c00a5200691c01a4600a91401a3f0068f801a3d00257c0695b01a55c0095300653c0194b00651c0194300a4fc0293d00a4ec0293701a4d40293300a4bc0292d00a4ac0392900a49c0692500a48c0292100217c0785b01e15c0085300613c0184b00611c0184300a0fc0283d00a0ec0283701e0d40283300a0bc0282d00a0ac0482900a09c0782500a08c0282101a07c0681b01a05c068130035b30c564be919000b5c00ad2000b40bb899001a3c0028c000c5d00715400b56c30d5400b4e006d2800b46002d0800a5dbc895401a3d0028e400a350028c6bb13d00e4e71313500e4c65c12d80c495b503d0120e7120350120c54202d3a409400b580031b30c458003142f136cc409b30f16c01a5830e06c01e18000b5c002d7000c5cc14542fe05000f1730305cbf41430525c8445730205c01614004c5cc0c17302050 16 65535 7 127 11 2047 22 4194303
def cc_35_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb402b185b101b002ad85a68e7bd66d9c464f418941804180349a3401340034002f892e822e012e002e002c831b231806178116031581069e0601038500860001 0x1e50005840002d0004858cf8151c10445f80d000b4001e50005840002d0004858cec151c00445f40d000c500125a3401646fc5517c1446081b00085c0061500184c0021133f03ccf40d33c02cce809000c5f00717800c5d002d7c00b5e002d7400b4f002d3800b4b006d2400b43002d0800b41002d038925fe109777f25b00a96778257bec9576f25300a94400a4f00293400a4b00291f2824500290c01a3f0068f401a3b0068def52350068cf6e15fda45776415b00e5675d157a445575415300e5440094f0025340094b00251ec414500250c0193f0064f40193b0064de8b1350064ce6112f8f44ae1a12778448f5305fd381774905b01216742057604157390530121440084f0021340084b00211dbe04500210c0183f0060f40183b0060dd7b0350060cd4702f48c0ad000272fc08ca901f21406c6201705004c00c5e00316800c5600314800b5a002d5802b4e006d3400a5d00a95401a4d00292400a4500290402a390068c40694d00e5240694500e5040292d01a4940784d012124078450121040282d01e09400c5f00316c00c5700314c00b5f002d7800b5d002d5c02b55002d4c00b52006d3c02b4b00ad2802b47bccd1801b4300295c00a5600a95401a4f00693802a4b00a92802a47cdc91801a4300690800a3f0028f800a3d00257c0095b00255c0095300653c0694b01a51c0194300a4fc0293d00a4ec0293701a4d40293300a4bc0292d00a4ac0392900a49c0692500a48c0292100217c0085b00215c0085300613c0784b01e11c0184300a0fc0283d00a0ec0283701e0d40283300a0bc0282d00a0ac0482900a09c0782500a08c0282101a07c0681b01a05c068130071b002c5800314001b68c2cd932d35400293000a40bb48d000c5e00316800c5600314800b5a002d5b0b346006d1400a4d00692400a4500290401a3dbc48d68a14d00e5273414500e5066012d8244957a04d012127330450121054602d3bc09400c580075b2f246cc2cd7001b50cc49b33016c01a5832f06c01e18001b4c0028f000a4c0028d32b124ca809001c5e00b16401c5200714401c50002d7800b5dcb4d3801b49006d0801b41006d032c25e00a9672925200a94400a4e00293401a3d0068e801a36bc08d6ec234c94536181450064f68713597c4b608125c78134fe0450060f5770355140b4ee02500f5b000a5c002940069688585920512400657001b40bac8d00193c00a94000c5d00316400c550031468a35d006d6726355006d4400b4dc94d1400a5d00a96400a5500294406a3aba88da1615601a5540094a0025180193e0064c80692a01a4986105d012167240550121440681d18005400b5c00f5b006c6cc889b21615c01a54004d6c00297000a5001e1a0fb0643ac0900185c 16 65535 7 127 11 2047 22 4194303
def cc_35_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x821bc29e00e65720b809acad41681319555c96a4b0240d2008a32bd15049884822210e186843021708a0c4c2203065030004a001 0xb40a4c5700595000f5b36346cd88db000b40d849b360260a6c5735b150d7c1b35e06001a9435c15cd6449005850d5805000b4001a50005840002d0003958d64552c7144a384d000b4001a50005840002d0003958d58552c6144a344d000c5000e9a35b264b149528c244a685b00095c0065500194c0025135a13cd604d357018d5405004d6c00717000c50002d7000b50002d034d06860c191c20445fc0d35215c00e540f605cd4097002a5014017000c5d00316400c5500314400b5d006d6400b55002d450125d00a9675125500a9446315d00e5674f15500e54583056d301540084a0021180183a0060d94802e304088aa01e05804b410543e097002a501445700395000314000b40002d4000b400031434d16c0125834c064d2c1534a044002d7000b4c002d7000b4c0028c000b40614170078500028c000b40610170058500135b34846cd1cdb000b40d189b345260d105b34316060c1734005001e94005950d041733e024cec05000b40 13 8191 5 31 11 2047 22 4194303
def cc_35_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf22ee2ec1e63e41de3caaca0c05be1ba2b05ae1aa2a0584e70a7006a36a064331a2e12642221e21260e20a2081023001 0xb5c002d3000b5c002d3000a30002d030525c01a94000a30002d02fe25c01e94002d6cdf91b37d36c002d030a25cdd89437c16cdec5837a06cde41837725c01a5437412401e14371024002d000694001e10000b4000a96374254cac912f8234002d000794001a10000b4000a96371254ca8912f723400314002b68dd8d9329354bd8d130926c00297001a5400693000a44dd44a373124dc80a37002400f5b001c5c00314000b5c002d4000b40da05a29b164b205128f1348445736d05c0121436b25c00a9405115c00317400c5900315400c51002d7401b59002d5400b5186c97402a59db095402a51a6c55b67155002528009460064e8019369884b9e312218c17404859da81540485121c06418011d705521225c00a9405005c01214000c50002d0000b50002d0000c50da09b003a60d9c59366154d9451000b5c002d3000b5c002d3000a30002d029c15c01a54000a30 12 4095 5 31 11 2047 22 4194303
def cc_35_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x17aaf0583b0148cfd1c128840861006 0x2d6c00717000c50002d7000b50002d0383268c289932c244be48d21225ce20170048503e09738615c00e54000c5d00316400c5500314400b5d006d6400b55002d470a256e0895400a4a00291801a3a0068da1b15d00e5678715500e5463f1297944850105d012167850550121452502930c08777254844570039503d81700485000314000b40002d4000b400031438336c00ad8382264e0495380244 11 2047 5 31 11 2047 22 4194303
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_35_28 (Nat.sub p 896)) (cc_35_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_35_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_35_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_35_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_35_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_35_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_35_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_35_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_35_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_35_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_35_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_35_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_35_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_35_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_35_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_35_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_35_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_35_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_35_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_35_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_35_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_35_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_35_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_35_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_35_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0x3394bfc405ce14aaf0c573850ab9ca5de01b6700993804a9c0244ce52def31b3796d9bc96cde4b06f21b3790c19ca57ddd2e6e0d9370251ba254dc0926e00a3714a9b8024ce529e7257f6d0b9b5255dad2e6d4157392bbb2a6cd94b26ca553652899c95bd7a366bcdb35e4d9af260d78366bc183392afae15cd55326aa4f3592a9aa934d540c6ac553550299c953ce42fea45734f4aba825cd3caae721774a2d9a5064d282a694113390b7a1c6cd0db66869b3434c1a196cd0cb067215f410b99d164ce81e67c1533a0699d02ccec2a674093390a600b47cdd2300292f1a6bf99945ccc22e34d772f4d99796ccbc36634d5f2969d94a5eca892654093294a58d345c68afe48d572468b92055c68aee449b31a2af8d05fc75aae3ad171d2ab8d05dc6d3663415c0148f8c25ec59ab62c958014776ac5bc489ae240d6d58b58726cc38b661c1b2d58af7e45ebf1af5f897afc4bb7e15ebf0aedf8573054b97e152c082e604142fc0bd7e05dbf02e5fa972fd2b97e052b562b5ecd26f64bd7b924bdc125ec94ad56ad7a24eb552d5e1162f06d978354b552bdd0d26e84bd74244bad225d0576e94897405db552b5aa53ee18ad70b56b8d225c295ae108b6a94db7d2e5aa51ed509f6c456b61ab5b4912d84ad6c145b5426dac972d508e00a37b4ca300252eb06bf67a45b3c22d60d76cb4d96596cb2c36560d5ec569d6295eb189258c052c52a558345ac12fd80d56c068b60045ac12ed7c5b2b04af5c46cae234571182b96815c354ac11bd6017eb36ab59b45acd2ad60176b12d958057004a3d5c57aac4ad561560049dccb16ea846b540359962d5489b2a42d95206c9962bd2517a926bd4925ea492ed24972924a54e150a48af524576982b94c150a482f524176920b949a5ca4cae52414a658ad46349a30af51a4928d02946152995ab50f1b2878c144340a1daa4ca95e6549f40c56a05ad502d5a8106b32a4d9fcae4ca91e7d29d3295a9e62c4f2db2796a9329579bda4cde97a6f4893a2549bcaece4d126f27b382449bc2ecca55a6509f344569a1ab4d0916694893415699426ccc5726508e00937989364c45b2418af2f35d979a2cbc97a416ad2cc5a9662b4b2d5a5949d20b46951aeca8d16554892a2369052b49d16a4e8ad2735693d2249c95a4148d2615c92da3c820a24268f23a4d91d1ac8491a4369521b4690d234848da410480092f8f9b647c5b21d8af1d35d8e9a2c7457a1d4ad1ac5a8d62b46ad5a3529d0ea468c1aec60d163148918136874ab45516a2a8ad153568ad2245455a1d28d1425c89da3c3a0621e68f11a4d88d1ac3c51a1f6950fb4687d2343c4da1d0280092b86db63d115e156bb0ab458552f42a57a150baf435682e2d420972102b90805c82e2b416d5a0b49d0594e82c26bd0d1a056bb02b4581d2240a8da052bcf42567fa2d3fd159fe6ad002447f92b3fc539e848cfa35d7d1a2bf4911f446cfa15e7d5a83ec8c1f5488fa1367a0ab3d3169e98acf4b567bd223d2959eb6a0f62307ad223d2559e929cf414600493bcc551e26d8f2154789363c45b1cf8aef025c77da3b9e8d1d96baecb4576926bb48d5d9248e79567422d3ac171d08ace8356745a53a2d19d148ce812473ca300248dcd08c0084b681afb92915c928ad035d7153638a5b1c50d8d03576fda737e179c0048e00146fc29340d15a04bedd3556e9a2b74515a04badc06c6812bb651b1b28d0d94606cda0364d51a046ed015f6b5aab5ad15ad48ad015d6ac3634055da58d8d2c686963034cd01a56a8d0137685b63429b1a12d8d012700423b3c1799c2acce0560041da9716d9846acc13552e2d3289b1942d8ca06c52e2bb05179826bcc125e6092eb04971824a4c595c62ca8304579822bac115c61d2e304549842a0c20506082f3041754b8acbe3495f02f2fa0917d028be05252dab2ef1b1778c0bc3405ddaa29695d4b49eb8c565c5ad2e2d597126aa5a4d5bc2e29691d6a8d8b54605ada02d4d514b2aea594f5922b2c8d69646acb223552ca6ac41714b28eaf35c5792e2bc5714b24eae04e52c2d2b1161586d8ac35452c2ba98d254c4bca624454d2a29857551688a613d53d2a2981754d688a603d52c2b0020dd484d8a406c49e2ba88d754468aa225e49dab27f1693f8ac9fb564fd2724ed193a6ba9d3454ed222748d9274ac9a45a4d22b268d59354889a25649d232641713168e939284a1a3a5a9352d46a941464a5a5252d192948c9413649c920020bd246d89206c40e2ba40d752068a9005e40cab2371691b8ac8db5646c27206519166ba8b34545d2222c0d9030ac8845a4422b220d59114888805640c2321c9710d68e8182c411a3a129350946a82046415a520ad190548c8203640c120020ad016d8634573edae9f6d14fb4bc7d95d3ec2f18cd58f18b47b25c3d8ae1ec170f18ac78b563c5271e2534f109c633463adae9d6d14ed48875a363ac2f18c958e48b472456391ab1cc910e44ac7204e319231c0db0e04d87006c318ab9b8d70dc4b86e05c318a39a4d74d268a6c2443491b1a4578d36a06a23034d221a44d8c60ac63c5a31e2b18ed58cd48863a56325a81948c0c94886395631ca718c1180104e62054301b6184150c02d86006c2b62b97c970bd68e569342ddae96ed14b849a5c2352dc1215a158ae8b45a15c2ba2b15cd58af69457b462bd2315c090ad08c008232a8b61541b0898ae5335d299a294c578894ac50c5a2862b142d58a129c44a46271ae938d149d4884e136224ab12d168968ac4b35625d2212c5588928c4a05c24da39124f08a68e47a4d23d1a9145188b69445b4622d231144d8892680081f2193610c1b0658ae4135d209a2904178652ac3ec5a1f62b0fad587d09c329461e1ae8f0d14794883c0361942b0e5168728ac393561cd220e41586508c3815c1bda38ca0f06668e35a4d1ad1a8cc1186769433b4619d230cc0d8650680081b18d3603715c5f4d82f96c17c36036d5c5b4b82d95c16c2e036d1c556ba2ab451552e8aa578550bc0da5612e2d0a0970502b82805c12e2b096d584b49a2594e12c27036918426b42435c109ab084d28458b0213461092b0849181b46c1db5d0eda287c9103b26c1d9260ec2f036558338b419c560cdab06c910332ac199260cc27036518286ba143450bd220504d82824c1405e0a5a80548c0294881403606c2b0391681c8ac0e35608d220385581c24c0f35007d1803c9101c0ac0e04e06c2300205c190a80aa6c05c2a02a5b0150d80145704cae024d1c022480635d031a281a9340d46a060140082b007168094b801c5600dab008d280468c0224600c0a004118010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 906 bds_35 (dagTraceF m_35 s_35 8 f_35) (cur_35 0) s_35 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 64 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_2 : treeBlockF 64 96 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_3 : treeBlockF 96 128 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_4 : treeBlockF 128 160 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_5 : treeBlockF 160 192 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_6 : treeBlockF 192 224 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_7 : treeBlockF 224 256 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_8 : treeBlockF 256 288 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_9 : treeBlockF 288 320 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_10 : treeBlockF 320 352 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_11 : treeBlockF 352 384 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_12 : treeBlockF 384 416 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_13 : treeBlockF 416 448 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_14 : treeBlockF 448 480 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_15 : treeBlockF 480 512 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_16 : treeBlockF 512 544 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_17 : treeBlockF 544 576 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_18 : treeBlockF 576 608 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_19 : treeBlockF 608 640 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_20 : treeBlockF 640 672 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_21 : treeBlockF 672 704 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_22 : treeBlockF 704 736 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_23 : treeBlockF 736 768 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_24 : treeBlockF 768 800 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_25 : treeBlockF 800 832 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_26 : treeBlockF 832 864 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_27 : treeBlockF 864 896 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_28 : treeBlockF 896 906 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nj_35_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_1 (fun _ h1 h2 => treeBlockF_at nb_35_2 h1 h2)
theorem nj_35_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_2 (fun _ h1 h2 => treeBlockF_at nb_35_3 h1 h2)
theorem nj_35_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_3 (fun _ h1 h2 => treeBlockF_at nb_35_4 h1 h2)
theorem nj_35_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_4 (fun _ h1 h2 => treeBlockF_at nb_35_5 h1 h2)
theorem nj_35_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_5 (fun _ h1 h2 => treeBlockF_at nb_35_6 h1 h2)
theorem nj_35_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_6 (fun _ h1 h2 => treeBlockF_at nb_35_7 h1 h2)
theorem nj_35_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_7 (fun _ h1 h2 => treeBlockF_at nb_35_8 h1 h2)
theorem nj_35_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_8 (fun _ h1 h2 => treeBlockF_at nb_35_9 h1 h2)
theorem nj_35_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_9 (fun _ h1 h2 => treeBlockF_at nb_35_10 h1 h2)
theorem nj_35_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_10 (fun _ h1 h2 => treeBlockF_at nb_35_11 h1 h2)
theorem nj_35_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_11 (fun _ h1 h2 => treeBlockF_at nb_35_12 h1 h2)
theorem nj_35_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_12 (fun _ h1 h2 => treeBlockF_at nb_35_13 h1 h2)
theorem nj_35_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_13 (fun _ h1 h2 => treeBlockF_at nb_35_14 h1 h2)
theorem nj_35_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_14 (fun _ h1 h2 => treeBlockF_at nb_35_15 h1 h2)
theorem nj_35_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_15 (fun _ h1 h2 => treeBlockF_at nb_35_16 h1 h2)
theorem nj_35_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_16 (fun _ h1 h2 => treeBlockF_at nb_35_17 h1 h2)
theorem nj_35_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_17 (fun _ h1 h2 => treeBlockF_at nb_35_18 h1 h2)
theorem nj_35_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_18 (fun _ h1 h2 => treeBlockF_at nb_35_19 h1 h2)
theorem nj_35_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_19 (fun _ h1 h2 => treeBlockF_at nb_35_20 h1 h2)
theorem nj_35_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_20 (fun _ h1 h2 => treeBlockF_at nb_35_21 h1 h2)
theorem nj_35_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_21 (fun _ h1 h2 => treeBlockF_at nb_35_22 h1 h2)
theorem nj_35_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_22 (fun _ h1 h2 => treeBlockF_at nb_35_23 h1 h2)
theorem nj_35_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_23 (fun _ h1 h2 => treeBlockF_at nb_35_24 h1 h2)
theorem nj_35_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_24 (fun _ h1 h2 => treeBlockF_at nb_35_25 h1 h2)
theorem nj_35_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_25 (fun _ h1 h2 => treeBlockF_at nb_35_26 h1 h2)
theorem nj_35_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_26 (fun _ h1 h2 => treeBlockF_at nb_35_27 h1 h2)
theorem nj_35_28 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_27 (fun _ h1 h2 => treeBlockF_at nb_35_28 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 906 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := nj_35_28
theorem lb_35 : LowerBin m_35 s_35 g_35 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xf0f0f0f0f0f0f0f0
def s_36 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_36 : Nat := 0x10101010101070
def ep_36 : Nat := 0x1000006000001000000000600010000000000060000000000000000000101010101010200010101010101040
theorem epk_36 : ep_36 = edgePack 0xf0f0f0f0f0f0f0f0 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 6, g_20), (m_21, s_21, 6, g_21), (m_24, s_24, 5, g_24), (m_27, s_27, 5, g_27), (m_31, s_31, 5, g_31), (m_10, s_10, 4, g_10), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_20
  · exact lb_21
  · exact lb_24
  · exact lb_27
  · exact lb_31
  · exact lb_10
  · exact lb_2
  · exact lb_6
theorem sub_36 : ∀ b ∈ bds_36, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x81017714750474817382730172027200720072007200700470006f816f016514628560055d855b05588556055600560055025500550054023fa914d600a80001 0x8140031642645101693824242016538221420021780585d0841380184a006118130420800f80283a00a0d8060320160b81f02d0160781e01d06c94019150002150008440020901b45000209000814065140008140580f0028340540b01401c002090008140071781c4520169781a2520165781815205c1780085a002158130520061380584d0480f80283a00a0d8030320160b81102d0160781001d00e8d00493401a490008540020d003a340124d0069240061100183400a8d0059340124900085400209002a340164d004924006110018240168d00293400e4900085400205005a3400a4d0039240061100181401c130018440101700085401ad780e35201ad380d3420169780c2520169380b24200e8f402a3a00a8d803a350168d00595e0285480594e0245080493d00a4e8029360124d4059340124b40392a00e4980492501a4900805e002168008560181480504e0061280184600c1080583e0160f40582e01e0b40581e01a07401c5f00316c00c5714d14c06b5f002d6c00b5713cd4c06b4f006d2c01b4712cd0c03a5f01697800a5b00295c05a5311c94803a4f01693801a4b00691c05a4310890803a3f0168ec07a3a00e8dc05a360168cc0495f0165780095b00255c059530e85480494f0165380194b00651c059430c45080493f0164ec0693a0124dc059360164cc0492f0124b40392b00e4a80392700e4980492509c4900585f0161780085b00216800857002158058530741480584f0161380184b006128018470061180584303c1080583f0160f80583b00a0e80583700a0d8058330080c80482f0120b80482d00e07c0381e00e07401b4f002d2c00b47ce0d0f3624f00292c00a47c6490f1523f0068ec01a37b508ced214f00252c00947abc50eab13f0064ec019379904ce4012f8704ae0d12773848dcc04f00212c0084767c10d9b03f0060ec018375280cd2602f4080acf30272b008c8801f19006c5501700404c0001f 16 65535 7 127 11 2047 22 4194303
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb806d82b506d01928a4028f063c08e063028b06203870596265017875d057404d413014c012823a402ef071018104080c101080400100001 0x3f340808a0f84901c9e03924018b305144052f00a520b49cf49083d1d05a36012bc12575e0a733142052740a4d9d8968392a0724c164941c920585d010b402158042a8584e30084160f850190482e0905a0e074040d008160102a02051c128230506e248dcd01c22836124072980a4d01c92038140724807179ca2905a5e6a4a4069380d2107a3a0b46cd057998a90194e0929a0a4e8149b3212d072540e4982c92839240b0bc881482c268184a0308c061142c1f090320905c120b41c0e8181a0302c060540c0a00c545c2a0ac5001c9e2913060070160d02c1a00b495c6820292435208094e0729ab44f948990292a0524c1613404228582e0d04416074040a8583405248160500da72b342034721a8c550a7291420327c0e4f41495029260b07a060d42c17068220b03a060540da780b4b0168ebcd0c352780a4b0148e1a90c351f81a3b0346e1a8cc1ca78394e012960251c1ca1ac1420727e0e4f80c9d8193707266a04c81c978392b052540e49c1493039230b09e0212c0423858430b07e060ec0c1b858330b05e160b82c15858270b0461a0881c0f8381e0b03a9494118a80185403088060912a2801824030288d1400c0a00824 14 16383 6 63 11 2047 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x940e9283920180a37f037e817e807c056aa343ce43013a12390238023800318d30822f822f80290d2802278127011622150214811303128101a2008200010000 0x6b200a68ba4c006962d12803a4cc64900e912b92061148072897c12024222f010032a80651170102d010018b37514405ac86b51074ba029541d1f06a32012bc0e576e0a70194a0328d5c508349f0293a0526c1a4c804970392a0124c02488242e808550907c1a0c81c1703829070441208560100481d010320205404088095401288ac08150085813c052680e491481004814038bd691480da486b410749a069141d1f06a32b22bc0256804ab571520329c0e534349f0293a0526c1a4c80c970392a0324c064882426818450907c1a0c81c1703829070441208540100481d03032060540c0881c5f018b60315ef22986b5f016b602d5c35a986b4f0369606d1c35a183a5f074bc0296c052d00a57014ac0e94ed92903a4f0749c0692c0d2501a470348c0e90eb12103a3f0747c0e8ec151d03a370546c0e8cc35190395f012b60255c1ca98394f032960651c1ca18393f0727c0e4ec1c9b839330d2640e4bc1c970392d090be0216c042b848530909e0612c0c23848430907e120f8241d84837090661a0c81c178382e0905a0e07c1c0f0381b070320e04c1c09048114e020c049006b24a2608c4a00e932212041160722a01253198a02f124010d0981800c2c1c0500b099501202c221304009248120901c92038140f491488e01d1a06948a2270124d03492028481c080160f2801c058340c06012490241203924070281e922711c03a340d291344e0249a0692405090341002c1e4c0380b0680c0c1c0a81b0500927812490062cca451014bc0e976492744242054740a8d804af009520b29cd4508349d059360925b204a82c93049250924816174042d00856010aa16138d0210583e18064120b40415008260104a020901c0f0381d802a09414024a602a340924812090249201c5e8c8a51497a212901a4e0749a0a8e8151b0595e7a2a4065380ca10693a0b26c124b61895059260924a124902c2f240520b09a061280c23018450b07c2c0c824168182a0304c060940c120381e0703b00940c8283f124 16 65535 7 127 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x988498808c198a838a808a808a017b1e79837980790179007881699e670567006700620a6200620061025c0a4430440042832cac025502000200010201000002 0x2a34049246a03c6202401c5e804527f25e7e25201a4e03a4d02a3a02a360593e069320492d049257805e038520184a018460683e0383d6903c03835038327d026038250581e0381d01c5401b54791407935000c5e03c5d00b597b35101b4d7a34901b457434102a4d06a4902a4506a410395d009550394d0094900945009410393e7813200859058510084d0084900845058410582e068220381e0381200c5400b4473150140387345001c5e764527535e00b5a00b567435201b4e03b4d02a3d06a3902a3506a310395e721520394d019450393d01939019350193101849058410183d0183901835058310582e068220381e0381200c546f1506c1400393c6a13000b496f3410094e0394d6e13e6a1320292a069260481d04815069240481401b4e6c3426b14e6a1420193e0393d0292a069260481d0481501b4f00b4b00b477034306a4f00a4b00a4706a4306a3f01a3b01a3706a330394f0394e0094b00947039436d1420393f0393e0193b0193703933691320392f0392b0692a0392703926039230484f0084b00847058430483f0183b01837058330482f0582b04827058230381f0481d0381b03817038150381300c54670380483401b4f00b4b00b476634302a4f00a4b00a4702a4302a3f01a3b01a3702a330394f0094b00947039430393f0193b01937039330292f0292b02927029230484f0084b00847058430483f0183b01837058330282f0282e0282b0282702823028220381f0381e0381b03817038130381201c5f00c5b00c578545306b5f00b5b00b5706b5306b4f01b4b01b4706b4303a5f03a5e00a5b00a5703a538125203a4f03a4e01a4b01a4703a437c24203a3f03a3b06a3a03a3703a3603a330495f0095b00957059530494f0194b01947059430493f0593e0593b0493705933069320392f0392e0492d039270392503923039220385f7705e0085b0085a008570085603853038520384f7104e0184b0184a018470184603843038420383f0683e0383d6803c0383b0283a0383702836038356503403833038320382703826038250381f0581e0381d6212c300106002c30010 16 65535 7 127 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x84036e2c6d026d006c816c80678a6780670167005a995982598059015900540a54005381528250845080441919d5188218010f910e820e010e00019900820001 0xc549f1380393401b4f00b4b00b479e34302a4f00a4b00a4702a4302a3f01a3b01a3702a330394f0094b00947059430393f0193b01937059330292f0292e0292b0292702923029220484f0084b00847048430483f0183b01837048330282f0282b02827028230481f0381b048190381704813048119b15c9913c9b45000b49993410084e0484d9703e8c0320282a068260381a038169702c00c599c45105a3e07a320095a009569a14e049420793e0493d9813c04935049320592e0492d0085e0485d9604e8b0420283a028360382a0382604816950159215c9013c9235001b4e903428e04e8c0420183e0483d0282a068260381a038168e02c06824038148c13c02834038246001401c5e9345205a3e07a329115e049520194a019460793e0493d8f13c04935049320592e0492d8d05e8b0520184e0484d0283a028360382a03826048168a01501c5f00c5b00c57a945306b5f00b5b00b5707b5306b4f01b4b01b4707b4303a5f00a5b00a5705a5303a4f01a4b01a4705a4303a3f05a3e05a3b03a3705a3307a320495fa615e0095b0095a009570095604953049520494fa214e0194b0194a019470194604943049420493f0793e0493da013c0493b0293a0493702936049359d13404933049320492f0592e0492d0485f0485e0085b0085704853940520484f0484e0184b0184704843890420483f0483b0683a0483704836048330382b0382a048290382703826048230482103817038160381567134140140393c00d64842608025003a4c7e24087148049447b06c008647605c018547404c0384886044038407003c660347305c6f03c6e02c00c598445100a5e03a5d8324e7e24202a3a02a360593e069320492d049250085a008567204e038420683e0383d6d03c038350383282026038250581e0381d7905c6c03c6b02c 16 65535 7 127 11 2047 20 1048575
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d818d808d018314810480817f827f017e027e007e007e007e007c047b817b807b0171144656450244813c113a833a802b9e2a032a0029811a9e180500300000 0x8340081400c59c445107b4ec23420794ec01420085e0785dbf04e0184a01846b10420783ebe03dbd02e0382a03826060220781ebc01db9350b7150008540084400834b94500083400814b745000814b403cb302c03824b201c008340081401c5eba45207b5eb83520795eb6152b505e0085a00856b10520184e0784d0783eb003daf02e0382a03826030220781eae01d01c5f00c5b00c57f145302b5f07b5e00b5b00b5707b53ed35202b4f07b4e01b4b01b4707b43e834205a5f00a5b00a57e425305a4f01a4b01a47e024305a3f05a3d02a3b02a3705a3506a330495f0795e0095b0095707953d81520494f0794e0194b0194707943cf1420493f0493d0293b0293a029370293604935c51340492f0592b0692a0492706926059230785f0785e0085b0085a008570085607853bb0520784f0784e0184b0184a018470184607843ad0420483f0483e0483d0782f0782e0582b0382a058270382607823020220281f0281e0281d9f234151240383c00d64ab24803a44a816c00964a515c01954a314c04948aa14404940a113c9e1349c060930500484c8b04001c5401b549204000c5e04c5d00b59a835101b4da734901b45a334102a4d07a4902a4507a4100959059510094d0094900945059410592e079220485d008550384d0084900845008410483e91032048190481100c5400b449b0501513801c5ea5452a435e00b5a00b56a335201b4e04b4d02a3d07a3902a3507a3101949059410193d0193901935059310592e079220485e9a0520484d018450383d018390183501831048190481100c5499050900400483c8c03001b4f00b4b00b47a134307a4f00a4b00a4707a4307a3f01a3b01a3707a330394f0094b00947059430393f0193b01937059330392f0592b03927059230484f0484e0084b0084704843980420483f0483e0183b01837048338f0320382f0482b0682a0482704826048230481f0381b0381a038170381604813 16 65535 7 127 11 2047 20 1048575
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb806e00b706d42b406cc1918a3c28e063808d062c28a061c3860592264017475c057004c412c14b0124239402af061014103080810008000 0xdd134dd340de450dc13402a3c0293400c59df45100b5e00b5207b4edb34205a3d05a350095e0495dda14ed1142d913d0293a0293607935029340392a039260785d0085a00856008550784eb60420483e0483d0782e0a0220281d0081a008160081500814d6350c1050d5134d5340d6450d413402a4c0293403924028140293401c5ed745207b5ed335201b4e01b4205a3d05a35d215ed11520194e0494dd013d0293a0293607935029340392a039260785ec00520784d0184a01846018450483e0483d0782e090220281d0181a01816018150181400c54cc250c924002a3cc7230ce038078340783400b49cc34100a4e02a4dcb23ec723200949059410392d039250784d008450782d008250581e0581207834039240782401b4ec9342c824ec724201a3e02a3d01939059310392d039250783d018350782d018250581e0581201b4f00b4b00b47cd34302a4f02a4e00a4b00a4702a43ca24202a3f02a3e01a3b01a3702a33c62320594f0094b00947059430593f0193b01937059330292f0392d0292b0292702925029230784f0084b00847078430783f0183b01837078330282f0282e0782d0581f0581e0581b058170581305812c3350c1150018540184401834c34500183401814c145001814 14 16383 6 63 11 2047 20 1048575
def cc_36_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b809a82938e9203918180237e837e017e007b856a23434e4281399238823801378126a225822501238323011222110210021000098d088207820780010d0002 0x3f80f19c04000d64005b43ecd80036b0f8350015a6404d2005688f53407f92400a911fa090048446681000695003488cc03065810003165f68a202b5d005aa802978054bafa24e00d25006919ea48400a3e0151d0028d8014640095902ca880a4e40b2620392d02c9480e4940b2420485d0042a80a0f8050720283202418b280c00905a00829004128020840903c058120052a00291192060c80200151a3d84a007248c703002412007179f08a402b4d00da2bdc978014b400a567a9290069380549a01a3e0151d0068d8034640194902ca080a4e40b2620392d02c9480e4940b2420484d00c2280a0f8050720283202418b180c00905a0182900c128060840903c0581200e2f80316c018aefc453015af80ad78016b600b5a005ab802d58056a6f9352015a780ad380369601b4a00da3806d1805686f43420152f80296c014ae02a530152780692c0348e02a430151f80a8f80547a0595f004ad80255c0b2a60594f00ca580651c0b2860293f01c9e80a4ec05272029370149a80a4cc0b2620292f0149580a4a40524e0292302c9081217c010b6008570242981213c03096018470242180a0fc0507c0483d0141780a0b805056028290141180a08809042c50200240f8120780903604817024098160499c26800d64781b03b0d4005698ea3406f8b035c54009298d11406689a0021a1880c0018585d02801e131e40900784458820358541720a00493c0249a003165e08a200b5e015aebbcd39d468403a3d01d1a802578012a40794e698a10124f5dc274079360249a8124d00d2540692603c2e802168010ac0085503c272e01080907a0083a0041b0020d4010680782e0701100a0780503ade1506182801253007468049340241a0124d0038bcec452759af3a8d480369c02b4d01d1e80e8d40f2bcdb15200ca70065080927ae913a03c9b0124d4092680692a0349301e179840a40784d00c250061180308a0483d00c1d0060d80306a0183403c170340880503c0281d0249a0120d0052680281402da639c93005488059440349c3984a009248038380601801e0b1ca05007824030100124d009068029340140a016d31c649802a4402ca201a4e1c42500492401c1c02c0c00f058e102803c1200c081bc6a0b7050 16 65535 7 127 11 2047 21 2097151
def cc_36_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a029981978497808b1989838980898089017a1e78837880780178007781689e660566006600610a6100610060025b0a4330430041832bac0155010001000002 0x22e0b90a02c8481600e8d009269000348401600717a3c8a51d35e8e1a9006d380569a03a3d01d1a8124f40926a0692e03491458178050a40184a00c2346c0d80506a0682e01416c1c0b00504a0282203c0f00a074038a801b548b92045cd40018bc02c5d005acc64d440369b1834900da2c48d04054ba00a55015268029240148a00a410151f4588c80729a0694901ca281a504010b207851004268021240108a078410141700a0880d03c068120062a002d12224a0b203888a2800717a288a51335e005ad002d5a246a401b4e015a680a97a204a402a4d00d2280a8f40347201a3500d1880e4f40d27203935034988061240f0820183d00c1c8060d40f0620282e0141101a0780d02400c54869284289000547908230005a4c34d040149c02a4d8611f4208c80725a05925024168120940b2480482400da7428d0a1249d0824200d1f00a8f40725a05925024168120940369e00b4b005a3c38d0c0549e02a4e0052580291c054870b2420151f80a8f80347601a3701519c1c8c80d29e0094b004a381a50c0d27e0193b00c9b81a4cc0525e0592d0149580a49c0524a029230242780212c0108e078430241f8060ec0306e07833014178120b405056028270141280a08c0903e0681b0240b81a04c018a9050380241a006d3c0169600b47821a180a93c0149600a470152180a8fc0347601a370151980e53c012960094701ca180e4fc032760193701c9980a4bc05256029270149181213c010960084702c218120fc030760183702c1980a0bc0505c0282b0141380a08c050440381f01c0f00e06c0702e0381301c0900717c018b600c5791a2980ad7c056bc00b5b005ab80ad4e3e6a402b4f015a7006d2c0368e02b438d1a101697c014b600a570352981693c0349601a470352180a8fc0b47a02a3b0151b80a8d4054660495f004ad80255c0f2a60494f00ca580651c0f2860293f0149f0124f40526e029350149980a4c80925e0692e02c9581249c0b246069220142fc54178010b60085a0042b802158050a60285201427c3c138030960184a00c2380611805086028420141b80a0d80506a0282f0341700a0b60c0580282b0141500a09c0704c028258181200a08c050440281f03c0f00a07600478ce020 16 65535 7 127 11 2047 21 2097151
def cc_36_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8430840082836cac6b826b806b016b00660a66006581658059195802580057815780528a5280520151024f044f0042991855170216810e110d020c810c800019 0xda7802d2c0168f3f3430152780292c0148e07a430151f8068ec0346e07a3302ca780252c0128e0594302c9f8064ec0326e0593302c9780a4ac0524e0592302427812138010960084702421cd81080907e0483e00c1d8060dc090672d0320241780a0ac05054028270141301208c0503e0481b02c0d01205c0902c048130062a4f44e00526801b4f005a5802d1e7868603a4f0052580291c0748603a3f00d1d8068dc074660294f004a580251c0d2860293f00c9d8064dc0d2660292f01c9700e4ac0524e0392301c9101213c0109600847024218120fc03076018370241980e0bc070560282701c1181207c05036048190140b81204c090233925c9b8944e51400169337341004270121366a07d2a0320141500a09807034058169a80c003166748a200a5a0052b4e09380948407a3e0251e8164e40b2620492a02c94cd84a00924c049210042f0121766809d290420141d00a0d80904d3302501c0d00e05a604b92e128981a8006d3a5c6852c04e950210060f80907a0282a0141300e0680b02d2c0180141201605254250028347f01200e050038bd314529792f0129480349401a4603d1f0128f40b27205931024950164a65a2500492602490cac17a520a40184e0242680a0e80506c048269401280e0680702c01c5f0062d80315e8e8a602b5f005ad802d5c0f6a602b4f00da5806d1c0f68604a5fa212f00296c014b400a570052b01294c094a404a4fa012700692c0349401a4700d2301290c0948404a3f03d1f0128f40b2be0095b004ab81654c0b29e0194b00ca381650c0b27e0293b02c9c80a4dc0b266059310249780e4b4092560492a02c94cf84a00924e0492601c92cec49009246049210242f812178010b60085702429cc81480909e0484e00c2580611c09087270420141d80a0e809072028370141b0120cc09062028270141300a0940903e0481b02c0d01205c0902c04813828922c80500547800d64911b0478d40056991c340928a4012512320d8008648a02e00615224098028489202200a1021c059040248882e4340b21805800c5991228802d78056bb2134e8e1a100e8f40746a0493d0249a81a4b80d2440085a0042b44013805085200360141a81a0b80505b0b02c0141280a0880f03c0281d 16 65535 7 127 11 2047 21 2097151
def cc_36_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x83808282820182008181729e72016f856c866b036a02698169806901690069006881599e590156852e512d022c81241122832280139e120312001181029e0005 0xe8d00726802814ada2800717ac08a400b5a005ab006d38036855f25e0052d00295abc4a401a4e00d250069180348407a3e5811e81e4e6ba2620392dae09480e496a02420785ead02901e0e40f0620182d00c1480a0940304200814580a601e5100f0b95802c0140e0c84c0032580192002c1c0440c00704800a58004ac53c1400546802924004a400e0929e8a001c5eaaa29002968014ac01a4e00d210168faa84655315e004ad00255aa42a40194e00ca5006518032855113e0149d00a4daa02640592e0889681617a9c0a40582902c10806074030320381500c08802050222780593402c2e5300b00703801c5f00e2f00316c018ae01c53cb22901ed7c016b600b57c89a9806d3c0369601b4700da181697c014b600a57c612980693c0349601a4700d218168fc0f47605a37c591981257f122bc0095b004abe1c54f002a40194f024a680652c032940194700ca30065140927f2713e03c9d8124dc0f266cf13202497a244b80b2560492702c918c448afa0bf7905e0042d802168010ae00856ba029d881480309e0184e02426d840feb207c0783b0141d01e0dc0506d57033568195580be9a05c0582b01c1501609c0704d4b0230781100607c0303c0181d5a11a4f44d00507800d64a49a400ad128c4d800a64a192e0069528249804a48a41220129027e2513c1249d0304c4140090992904000e2a006d526008000c5e0262e802d668c6a201b4da29a4806d168268200a5903d288029340149200a4503d2080e5340b2920394502ca08164a40b2420485d0042a80a1340109200845004208120fa5e064048290241080315001689390505a11c00717a868a54235e005ad002d5a826a401b4e025a68069240f48201a3d00d1c8068d40f4620393d02c9c80e4d40b2620592902c9081217a700a40484d00c2280a0f4030720183500c188120a40904200c549b8284b8100090792a030 16 65535 7 127 11 2047 21 2097151
def cc_36_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1ba9ba0ba0b8185a8218208208016e96c16a16a06436405c45c05c05c05635605604e44e04e04e048315a086023001 0x13142fe8c000c5c026285f8580012b801950004345cc180010a8008540062f5cd174016b201b51005a6802d240168a01b4101526df09240548b5e24101ca6dec5240728b521410042cde81440109a00849004228061065605cd20224680f0d00480108800814b98b6002592f00b97704c03c225d80f00b0697502c0040e0021500108802834b60165a0091680796b02c03412594072d80796b03401c125a00f00d0681502cb200e5940d2c8048008149489f3444c91625c331220042f5cc1740309d7204db881f5c00f6de0780283a0141b5b80d405068b1032b68175a80b6d20580382a01c1359c0940704813022b300f58c075a02800193c00c9801e1216008002834005ac002962b60a000a48 12 4095 5 31 11 2047 21 2097151
def cc_36_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x911c910086165ecf5e015e005e005c834b234904490047834584408a3e843e803d033b04360a2f8d2f80249622841c0d119511011100108110801001011e0002 0x18bc04c5d005ac806d440169a00b49005a2806d040549a07a490152281e9040729a0594901ca2816504090ba0085500c268021240108a0084100c1c8120c40905c078220240f016048018b201c51005ad002d64016ac04b5100da7012d340f47204a3102c9c8124c4010bc0485d00c250061180906d9d03503c1701e0880b03c0581200e2f80316c018ae01c53025afe78d78016b600b5a005ab802d58096a604b5200da7806d380969a07a5f0052d80295c0f4a601a4f00d2580691c0348604a3f0151e8128ec0f47204a370151a8128cc094620595f004ad80255c0b2a60194f00ca580651c032860493f01c9e8124ec0b2720493701c9a8124cc092620592f02c9581649c0b2460485f0242f00216c010ae04853ce02900612c030940184900c23806118030860484100c1b8060d80306a0482f024170120ac0904e0482303c1101207c0903c0481b0240b81204c0b0240195000e286649033028000c5e00e2e802d672a6a200a59c8128802578012b200952c40a8e185400929b9a14acb8a30125166227cd7132498970e448afe0ba0085a0042b002154010a80484d004250021180108a00844b001f2e80caaa05c1c02200c0f006075ac280c11305c82064c0d001460d503000c1064d14001460d403000c10655581a62800493c6009800a121700815e03cca01c6480d162060381301189006c0c31c048009201b8100060431c8a0009201b01000604320ac03513002496088480070701a030a901663c0a31a0481302002da20165300f2780492c04890574130050895403c01c1a5400b00d0500682401810003178098ba00b5e005a9006d380369a01b45025a101e9240948205949024a0802168010ac04846c50228060f80907a0782e03c110160780b02404a5c00caa002150010298856002536002990094b801a54bc0ae006552f40d80086400c0e0020600102800810024a68065280328c01945c209f3044cb0425c23122024268021280108c00845ad81f2dc0ca9e05c1902200c0e8020680102c008150040a013143088a1824500062f003164018a401c51c3228002578092bb8514d00ca50065180328b8313e600996044b8442457e05d0042d002158010aa0184e02426d680f96c0654e02e0c01100607401034008160040a802050032a000854 16 65535 7 127 11 2047 21 2097151
def cc_36_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf909de2b886f002d713ae035c05e9abd017a02f00d989ad0d540ea40d480a7054c0620f4381820af819e41bb827602ec01d40ba80573cac054428051 0x1bf45000c900f808001021c15601e8980124b03024003838120186940b380051be02409810016d100b2980793c024960284835c09802844d381e00e0d3460580682803412018080012a001854ddab00031a0098c185150004a6002500030b17205000c22003178018a400b5e005ad002d58016a401b4eb91a680a8f77247202a35d791880e4f77027203935d2898806126f00820083d0041c8060d4010633402e6d0112580787802400814b90ae006552f40d9b604c03c226d40f00b069b402c00c0e364500012780093003c242f81000506801b5800d2c6101400347003a3401c9a00a050018b3b1451005af002d480369401b460052f002968014ac00a52d81270069280348daf24203d1f2f88f40f273ae13101c96eb44a40724ba312103c2760c1080f07207831004168020a40504a008210040a2f85300f2880786cd581600a070762600092c004900160e03e0600382400d2c006563040a002a34014920064e00704800c59d4228802978014a401a4a00d230168fb4e4640095e004ad002558012a5a614e00ca500651b4a285a413e0149d00a4db462640592e0f89681613b020840582902c108020740103203815004088020503e2780593402c366840b00703800c5f0062d803164018ae00c53e3a28802d7c016b600b57005a981ed3c0369601b47e11a180297c014b600a570052981693c0349601a47de9218168fc0f47605a37de11980257c092ba0095b004ad00255c012ac00955024a7e705380329601947c38a1e005080927f3213e03c9d8124dc0f266d813202497a504b80b2560492702c918e8488010be0085e0242eee813f6e09c0184b00c2500611c0308db3043b10216c80ff5807c0783b0141d01e0dc0506daa0335d8196a40bf4405c0582b01c1501609c0704da00230e81100207c0103c0081d 15 32767 7 127 11 2047 21 2097151
def cc_36_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e00941492049181908290018f028f008f008f008f008d048c818c018c0082145756491c21cf2101210021001f830e230c040c000a830884038a018401800003 0x3165e645101ad39e434201a939e22420025780695d7845380194a006519d314201a4f9e013d01a4b9df12d012075de0190120540601176cd41d9250002550009440024d1db4500024d000924765140009247584f1d512c750060048140024d000924007179dc45201ad79da35201a979d825275c5780095a002559d31520065380694d01a4f9d213d01a4b9d112d012075d00190120540301100717c00c5b00315e0b45300ad7c06b5e002d6c00b5701ad4e0735200ad3c06b4e006d2c01b4701ad0e0234200e97c06a5e00296c00a5701a94dfa25200e93c06a4e00692c01a4701a90df124200e8fc03a3d00a8ec02a3a00a8dc02a3600e8d5e723401a57c0695e00256c0095a00255c0095601a54ddd15201a53c0694e00652c0194a00651c0194601a50dcf14200e4fc0393e00e4f40292f00a4b80292d01617c0085b00215dbc05301613c0184b00611d8b0430160fc0583d00a0ec028370160d4068330160bc0782d00e0ac0382701a0940582301607c0481d01a06c0681901605c0481501a04c0201100317800c52002d7800b5a002d5800b52006d3804b4d00a8f407a3900a8d407a3100e4f40593900e4d40593100216404851012134018450020f4018390020d4008310120b8078220120780581200317c00c5e01317400b5f002d6c00b57002d4c01b4f006d3404b4b734d2401b47006d1404b43012d0400a5f00296c00a5700294c04a4f00a93404a4b01e92404a4700a91404a4301290407a3f0068ec01a3701e8cc0095f00256c0095700254c0494f00e5340494b0165240494700e514049430125040593f0064ec019370164cc0592f0164ac0592701648c0085b0021680085900215c0085600214c0485100211c008460021140483f0120f80183b0060dc048336240c80482f0120b80482b01209c0482301e0880481f0120780481b01205c0481301604800950003141ca24072450000c5e00317401b59718d4401a597049440195e0065640195262054586150012535cb14a720518049454e84f8df1322704b8411226ec1740185a006158018550061500484d00612801846006114018446c40f8c40326a00b8260220020780081d378500b713030c101c40340068c0dd030002081c44500068c0dc030002081c656036c5000493c2d84c002848308101af03c7140e1c30342c40c040130064480250306fc090019200fc08000810 16 65535 7 127 11 2047 22 4194303
def cc_36_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb906dc2b606d41938a44290064008f063428c0624388059a266017c75e057804e413414d012c23b4032f08101c1050810102080800104001 0x7fcd02004507f88d002a3c00a8d000c5980514400b5e002d4806b4e7f4d0800a5e00e975fc24e7cc909fb23d00a8e802a3601a8d402a3401a5740095a0025580095501a539d814200e4f80393d00a4b40092a002498009250024900583d0160d40482d01209406819030045f835078c541f72347dcd01f84507d88d002a4c00a8d00292401209002a34007179f945201ad79f5352006d3801b427d0979f325200693803a4d7c88f402a3a00a8d806a3500a8d00695e7885480694d006528019460065140393e00e4f40292d0064a801926006494019240160f4058350120b40482501a0640b011003151ee2507ac90002a3c7a48c1f013801a4d006934002d25ee34100293802a4d7b48f9e923201a5340094501a4b400925002124058410120b4048250160640581101a4d00692401209001b4e7acd09ea24e7a490801a3e00a8f40693d0064d40692d006494018390160c40482d0120940581901604401b4f002d2c00b477bcd0c02a4f00a93800a4b00291c02a437b090802a3f00a8f801a3b0068dc02a337a08c80694f00252c0094701a50c0693f0064ec0193701a4cc0292f00a4b80692d01613c0084b00211c058430160fc0183b0060dc0583300a0bc0482d00a0ac0282700a0940282301607c0581b0160640581701604c05811794d41e3250006550019440064d1e54500064d00192478d140019240024d000924 14 16383 6 63 11 2047 22 4194303
def cc_36_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc83b6ac8c558c008c008b028b008a02830e818381016fa36e036d816d806b0559a332ce320129122802278127011622150214811303128101a2008200010000 0x31521f13800e4d001b4f002d2c00b47878d0c02a4f00292c00a4700a90c02a3f0068ec01a3700a8cc0394f00252c0094701650c0393f0064ec019370164cc0292f00a4b80292b00a49c0292300a4880484f00212c0084701210c0483f0060ec018370120cc0282f00a0ac0282700a08c0481f00e06c0481900e05c0481301204401c5f00316c00c578f514c02b5f00ad7800b5b002d5c02b538e4d4802b4f00ad3801b4b006d1c02b438d0d0803a5f00296c00a5701a94c03a4f00692c01a4701a90c02a3f00a8f803a3d00a8dc02a3500a8cc02a3200a57e2f15e00256c0095a00255c0095600a54c0295200a53e2914e00652c0194a00651c0194600a50c0294200a4dc0293600a4d40292f01a4b80292d01617c0085b00215c0785301613c0184b00611c0784300a0fc0583d00a0ec0283700a0d4028330160bc0382b01a0a40382701608c0782100a07c0281d00a06c0281a01e0662001800a05c028160120561d01400a04c028118688f1f01208604f1f012000359000b68854d8001b58848d4002b4c86cd2002b4483cd021924800a9121714800e511ef12000695001a447b84c1ed1200031661545100ad7400b5500297802a5d85093801a4a00691a0f2420028f802a3a0028d800a3200e5740095500a4f80293900a4c8039317b04c00392d0024a40092500248400859016144028390160c40482d0160a4048250160840381901604400a54002911eb1307a848002a347a44c0039248400a00482400717a1245200ad3401b4584497800a5a00295a0f25200693802a4d0068f802a3a0068d801a3200e5340194500a4f80293900a4c8039317a04c00392d0064a40192500648401849016104028390160c40482d0160a4048250160840381901604401c5f00316c00c5785914c02b5f00ad7800b5b002d6800b57002d5802b5384cd4802b4f00ad3801b4b006d2801b47006d1802b43838d0802a5f00296c00a5700a94c02a4f00692c01a4700a90c02a3f00a8f802a3d00e57c0095b00255c0395300e53c0194b00651c0394300a4fc0293e00e4f40292f00a4b80292b00a4a40292300a4880392179c4800585f00216c0085701614c0584f00612c0184701610c0283f0120f40283b00a0e40283700a0d4028330160c40282f00a0ac0282900a09c028230160840381f00e06c0381900e05c03813016045f02340035920a360818d4002b4c810d02012607e494003a4c7cc901ef2340025a1e6160006561dc15001a5320c14801a511d31407e0941db15000e8f003a340031660a451002d7802b5d824d3a0434200297800a5201a939f524200e8f60823a01a8d803a3500e8d00695d002568009560025540694e7685080393d0024e8009360024d40093400a4b80292d0120f40483501e0b40682501a0640e011800941e515000e93003a3400e4d00483400e8d001c5e81914a0535e810d4801b4e00ad3406a5e7f494801a4e00690803a3d80c8e806a3600e8d403a3401a579e415201a5340194a0065180194500e4f40193a0064d8019350064d00292e00a4b40483d0120d40782d01a0940681903404600350764541ff234 16 65535 7 127 11 2047 22 4194303
def cc_36_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd07311ca0b241c902c19ae0ab41a912a4090663438d023408c05b9e6b0dac06a05a8069052de46151804600f0a3c00f003a08c0a00c0000 0xa8f000d648f0d823835000ad32363408fc92003a448cc5b0009648b8570019548b0530029488f8510029408a00621e0148ac5722701889806000c598f114400b5e00ad763b34e8d8d0803a3d00e8d40095a00255a2a14e00a50a3a13600a4d40692e00a4b40483d0120d40682901e0840281a01e0662501800a058028118c45722401888c06003a348684d00483488806001c5e8e114a3735e8d8d4801b4e00ad3403a3d00e8d63015e00a5480194a00651a3513600a4d40692e00a4b40483d0120d40682901e0840281a01e0662101800a0580281100715001b548c49023135000317802c5d002d6633351006d3632349006d162c34100a97400a5500a93400a4900291400a4100a8fa3023200256406951002534009490025140694100a4b802922012134078490121140784101a0640781100315000b448ac941d51388ad14001c5e8b914a2d35e002d6800b568b0d4801b4e00ad3402a5e8a894802a4d00691402a3d0068e401a350068c40194901a5040193d0064e40193501a4c40292e00a4880483d01e0e40483501e0c40681901e04400c5489c9422424000a8f222230002d262734100293802a4d8988fa2223200e4b4039250120b40582500e49005824006d3a2434288c93a222420068f802a3d00e4b4039250120b405825006d3c00b4b002d1e2834300a93c02a4e00292c00a4700a90e2524200a8fc02a3e0068ec01a3700a8ce2123200e53c0094b00251c0694300e4fc0193b0064dc0693300a4bc0392d00a4ac0292700a4940292301e13c0084b00211c0784301e0fc0183b0060dc0783300a0bc0582d00a0ac0282700a0940282301a07c0381b00e05c06813 14 16383 6 63 11 2047 22 4194303
def cc_36_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x989e970397009681879e8682868086018581858079197802780077817701750475006899660566006600610a6100610060025b0a4330430041832bac01550002 0xc5e00f17400b59980d4401b4d97cd2401b4596cd0400a5901a94400a4d00292400a4501a9040395d0025540294d002524009450025040393e9444c80392900e4840484d016124048450161040582901608400c54002d12581507588e001c5e97514a5c35e002d6800b5696cd4801b4e00ed3401a4901a90401a3d0068e401a3501a8c40395e95c5480394d0065140293d0064e4019350064c40392900e4840483d0160e4048350160c4058290160865825c92c0a25845092806000c5996514400a5a00295a5724e00e90806a3e00e8f40095e00e5765614e93c5080293a00a4d803926954494058390160c40382a0160a64902800e098038210120740481594897248028948d424701800a4d2181249180a00481400717a5345294497803a5200692801a4601a8f803a3d94057a4f1520065380394d00a4e80293600e49a4e1250160e40583100e0a8058299140a00382600e0840481d01205400c5492c5424814000e4f246130002d264b3410025380394d9284fa4613200a4a8029260120740581500a49005814006d3a4834291c53a461420064f80393d00a4a80292601207405815006d3c00b4b002d1e4c34300a93c00a4b00291c06a4300a8fc01a3b0068dc06a3300e53c0394e00252c0094700e50e4914200e4fc0393e0064ec0193700e4ce4513200e4bc0292b00a4a80292700a4980392301613c0084b00211c058430160fc0183b0060dc058330160bc0282b00a09c0582300e07c0581d00a06c0381700e054038130031524323800a8d001b4f002d2c00b47908d0c02a4f00292c00a4701a90c02a3f0068ec01a3701a8cc0494f00252c0094701250c0493f0064ec019370124cc0492f00a4ac0492900a49c049230124840384f00212c0084700e10c0383f0060ec0183700e0cc0382f00a0ac0382900a09c0382300e0840381f00e06c0281700e04c01c5f00316c00c5798514c02b5f002d6c00b5701ad4c02b4f006d2c01b4701ad0c03a5f97897800a5b00296800a5700295803a5300e94803a4f96893801a4b00692801a4700691803a4300e90803a3f01a8f803a3d00e57c0395e00256c0095700e54e5415200e53c0394e00652c0194700e50e4d14200a4ec0293a00e4e40293700a4d80393300e4c40292700a4980292501617c0085b00215c0585301613c0184b00611c058430160fc0283b0160e4028370160cc0583100e0bc0382d00e0ac0382a0160a64402800e09c038260120964102400e08c0382100e07c0581d00e06c0381700e054038137544921f024 16 65535 7 127 11 2047 22 4194303
def cc_36_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xe607cc039807300e601c41320d6106bf077c06f805f00bd03780678f4e81980b241a3c1c7808e031a06300b71e6d02d0145e88a82140206440018000 0x28013c9fc4d0048149ec0f0078349e80b01401c93c8f9f323200257a8915d00653a8814da1c4fa8613da144f00293a00a4da8413500a4d1d3132a0c4ba8112d1f80a4440210120767e01a9f40667c0189e405804815012050130117c890001a3c0068c00694874850002934002d6000a589cc54000a489cd1400282400717a76452002d6800b56006d3801b429d497800a5a00295a7425200693801a4a00691801a4201a8f9d223d01a57a7215201a4e4069310064b40192900a4940192101a0e4e30310120b671029012094e1021002491d224c01a9100695c9bc4f00292c10c4c00592c040480018380060c0048249ac940009580021626b4500021200392400717a6c45201697a6a25200256800956006538019420164f8e21320164b8059229a41780085a002159c00520061380184a006118018429a00f80283a00a0d8e10320060b80182a00e098018220160781001d002490101280164900585c9980f00482c00717c01c5e00316c00c5700714ea645201ad7c00b5b002d5ea1353006d3c01b4b006d1c01b4300e97e9f25e00296c00a57a7494e9625200693c03a4d00692c01a4a00691c01a4600691403a3f9348f806a3b00e8dc06a337c48ca9315fa3c5780095b0025680095700255a8a1539e05480194f0065380394d9dc4fe7013e01a4ec0293a01a4dc029369b84cdcf1320064bc0192e0064b40585f00216c008576f414c0184f00612c0184700610c0583f01a0ec058373800cc0582f00e0ac7c02900e09c058231080840581f0120766d01b99c064058170120566501303c045d623490c0d00293c0035926334800ad126026c0029925d25c0069525b24c00e9226224400e9025916094c5400394c93c5024c02890809001c54006d5252140 15 32767 7 127 11 2047 22 4194303
def cc_36_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8123a357eabc15e02e85740b813ef1e08ec26493201884c402fa1608b005422a00c4858428214007183800c8060030000c000000 0x3b5c006950009540024929e56000edb000b6400ed7001b54a3897001a54a445b0009640064b0009280024900092000e93401a4a00691801a45a688f9e323200e5340094a002518009459cc4f9d91320064b40092a00249800925002492980290940866b01906c04403c50a691429845000317800c5900314801c51a7114000a5e00e9769b24d00692801a460069169923e7888ca9415d002568009560025540194e00e5367213e7604c80192d0024a80092600249400924a5c0a4240219a80641a0110069400095400f1429546000317003c50a5098000a5c00694000968a245800095400255000c5ea2517400b59006d4400b4d002d2400b45006d0402a4da4892402a459d090400959a445440094d002524009450065065012e7d04880484da40124048457001047f019114044009440024928926c0029928e15ca3453006944a304f00092ca2c060058140025500094400a4d2800189ec051d613ca084b27f01801e052821340024927a014 13 8191 5 31 11 2047 22 4194303
def cc_36_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe06bc83bc01bc00bb81ac9eac01a985a686a503a481a401951e9481920569d15b9c5b805096294f288128802880270315a313841380120310040b0a0b000016 0x7ec90000a3c0028c00694878050002934006d6001a58a6854001a3800a09000c59af514400b5e002d4801b4a006d1800a5e00296800a5600294abc24e00692801a46aec90806a3e7808f40694ea645080693901a4c40092d0024a4029250024840683939c0c40482dae80a4048253940840092478093006a4401a5b2b813c00a4b0481300164b01e1200020e00083001209298250006560018580060e003924003166b545101693a9724200257800952006528019460164f8e61320164b8059220021780085a00215800852ad01380184a0061198f042acc0f80283a00a0d8e50320020b80082a00e098008220160781e01d0024901e1280164900586cac40f00482c00317c00c5b00316400c5700314ecd451002d7c00b5b002d5c00b5301ad3c01b4b006d1ec834300297c03a5d00296c00a5a00295c00a5600295403a4fab093801a4b00691e9d243a5890803a3f9508f806a3b00e8dc06a337e88c80095f0025780395db1853ec314e00652c0194a00651c01946afc50e78142af84feb913e01a4ec0293a01a4dc02936adc4cddd1320024bc0092e0024b40085f00216c0085700214c0584f00612c0184763010c0583f01a0ec058373900cc0582f00e0ac8102900e09c0582311c0840581f012076b601bac806405817012056b001307404400c5e00f17400b59006d4400b4d002d2400b45006d0402a4d01a92402a4501a9040395d0025540194d002524009450025040193900e4c40392e01a4880484d016124048450161040381901604400c5900714400b5a002d6400b5600ed4401b4e00ed3406a3900e8c40095e00e5740194a00651803936ab44d40692e01a4880583900e0c40581901604401c5f00316c00c5700714c03b5fab8d7800b5b002d6800b57002d5803b5300ed4801b4f006d3803b4d01a97c00a5b00295c06a5300693c01a4b00691c01a4300e8fc02a3d00e8ec06a3900e8dc02a3500e8cc03a3100e57c0395e00256c0095700e54eac15200652c0194a006524019470065180194300e504019370064d80193500e4bc0392e00e4ac0392700e48c0692201617c0085b00215c0585300613c0184b00611c0184300e0fc0383d00e0ec0583900e0dc0483500e0cc038310160bc0582b01609c0582300e07c0381b00e0640381700e04c0581100694001c50aa4902a804000317801c5d002d66a535100297800a5900294a9e251a7094003a4daa892aa724600e9165323e7e48ca9515d002568009560025540095400e5340094a002518009450025127613e7704c80192e0064b400859704144800291180866c019070045f824078c8c1db140a8c4d000a307dc4c001920a8d14000a307d84c001920a95581f524000e8f1e223000a521da1409d04f2a4138a884d1d313000317803c5d002d7800b52006d3801b4d006d1403b4201a92403a410025680095600e51aa01450064f80393d01a4b8069220161240384101606405811 16 65535 7 127 11 2047 22 4194303
def cc_36_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xab85a886a703a700a681a601a581969e960193856b515d1c35cf35013500350033832223200420001e831c84178a1682120912001200051a0500048104800009 0x7448e006a3401a572df14c00e4f0e914001e4f0ae130006120018400120d2db35000256000858b6d1400084800a4d001c5eb7114807b5eb68d480095a0025580194e0065080793e01e4c80792e13448ad905e002168008567141480184e006128018460061080183e0060e8028360060cad802e00e0a8038261300880781e2b807400a342b84e00793401e172d604c0120f001c5f00717800c5b00315c01c53c4114802b5fc38d7800b5b002d5f0c353c14d4801b4f00ad3401b4b006d2801b47006d1801b45c0897efe25e00296c00a5a00295c00a56be494ee725200693c01a4e00a93401a3f0068f801a3d01a57c0095b00255ec815300653c0194b00651c0194301a4fc0293b8d04e40293701a4ce0213101a4bc0392db984aee012901a49c03925b7848dcf12101e17c0085b00215dc205300613c0184b00611c0184301e0fc0283b4680e40283701e0cce803101e0bc0482db740aed702901e09c04825b5408cad02101e07c0681b01a05c4b01300317800c52002d7800b5a002d5800b52006d3803b4d00a8f406a3900a8d406a310025640395100e534019450024f4019390024d40093100e4b8069220120f4058390120d40583100e0640581100317c00c5e00f17400b5f002d6c00b57002d4c01b4f006d3403b4bb4cd2401b47006d1403b4300ed0400a5f00296c00a5700294c03a4f00a93403a4b01a92403a4700a91403a4300e90406a3f0068ec01a3701a8cc0095b0025680095900255c0095600254c0395100251c009460025140393f00e4f80193b0064dc03933a7c4c80392f00e4b80392b00e49c0392301a4880085f00216c0085700214c0384f00e1340384b016124038470121140384300e1040583f0060ec018370160cc0582f0160ac0582701608c0381f00e06c0381900e05c0381301604400a50003142d0240b3c10000c5e00317401b59b30d4401a5e00696401a52a789469c25000e936d124ab3891803a459648fa01232b1c5740195a006558019550065500394d0065280194600651401944af44f9e61320024b80092d006165900512100a44a021ad406426011800901d9230794502ca1340068c1ff130002482ca4500068c1fe130002482cc5607f490003a3c7608c002948790502bb13cb2c4e2c913474c4c000a50006552c75600031a003c60a6c94000a4c00290001958a205400194400317800c52002d7800b5a002d5800b52006d3a8834d00a8f6c523900a8d6bb2310065268e1410024f4009390064d4009319584b9fc1220120f6c40390120d58f03120c064490110024928825c0069529116cb0853006944b044f00192cb0006005814 16 65535 7 127 11 2047 22 4194303
def cc_36_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7ac41c21c20c20b09ae1ac1ac0a63a03a00a00a009849809809239209209209208a457a4a64434404214013e103e001 0xc5ebe117400b59006d4400b4d002d2400b45006d0400a59c0494400a4d00292400a450069040394dc0052403945b2c506371298144840484dbfc124048457141051d0293ac08400a440028d2f836c002d92fd25cbf093000a3cbec4a006924be80a00782400295000a440028d2f1124ba809003924bbc0a2e9024bc44f1d512cbb806005814bbc4a2ee124012092ea13c2c84b2e901801605000a5ebe097401a4ebdc936f623ebd48f6361398104c40392dbd04aaf3129bc84a2f012600e4940392474c4851c0393a80c40482dbb40aaec029bac0a2e8026012094048242c40860324001a8f1d12300065200194000e4d2e435000296000958b911400094800a0d001c5eb9514806b5eb8cd4800a5a00295801a4e00690806a3e01a8cae215e00256800956b2c5480194e006528019460065080193e0064e8029360064c80692e7444b4068291380840481db840640481513004400a34 12 4095 5 31 11 2047 22 4194303
def cc_36_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc401c381b49eb401b18589517b1c7b00701648cf4801480048004683352335002a162804218d171516811680160116001581069e058205010089000100000000 0x183800a4d000c59c7d14407b4ec18d080095e0025480194a0065180793e01e4c80792e1444880085e0021680085600214b1e04e006128018466501080083e0020e8028360020cb1d02e00e0a8038261400880781e2f007400a342f04e00793401e1b31b04c0120f000c5f00316c00c5900315c00c53cc514400b5f00ad7400b5b002d6800b57002d5800b5500ad3f1634e006d2c01b47c30d0f0534200297c00a5e00a9772f24fcb093801a4b00692801a4700691b28243b9c90800a3f0028f800a3d00257c0095b00255c0095301a53c0194b00651ea114301a4fc0293b8e44e40293701a4ce0713101a4bc0392dc9c4af2312901a49c03925c8448ddd12100217c0085b00215c0085301e13c0184b00611d9104301e0fc0283b47c0e40283701e0cced03101e0bc0482dc800af1c02901e09c04825c6808cbb02101e07c0681b01a05c4f01300317802c5d002d6401b51002d3400b49002d1401b4100a97400a5500693400a4900291400a410068e402a3100e5340694900e5140694100a4a406921012134078490121140784100a0a40782100316401c51002d6800b59002d5802b51006d3802b4d00297802a5d00692801a4600a8db1723501a4e40293101a4a40692101e0e40283101e0a40782100717c00c5b00315c01c5300ad7f1835e002d6c00b5a002d5c00b5600ad4c02b52006d3c01b4e00ad3402a5f00a97800a5b00295c02a53c5894801a4b00692801a4900691c01a4600690c02a410068dc01a360068d40695f00256c0095701a54c0194f00652c0194700650c0293f00a4f40293b01a4e40293700e4d40293300a4c40292f00a4ac0292900a49c0292301a4840785f00216c0085701e14c0184f00612c0184700610c0283f00a0f40283b01e0e4028370120d40283300a0c40282f00a0ac0282900a09c0282301e0840681f01a06c0681701a04c01b5000714313140c4810000c5e00717400b5e002d6400b52c34d470b35000ad371434ac44d1802b45c1097400a5a00295800a5500295002a4d00292800a4600291400a440068f801a3d002566cc1518e04e606131b944a5dc121002165c60514780e4ec031b700a4ba02100317802c5d002d7800b52006d3801b4d006d1402b4200296800a5600a91b0f2450068f802a3d01a5240294101a4a40692101e1240284101e0a40782100b17001b5400295000a34c3558002c6c00319002c5c007152fd35c006d530126c00299001a3c0028e000a340028c002b4d006d2801b46006d1402a4d00292800a4600291401a3d0028e800a360028d400a34c244e5e5131b904a5db121c1c0e4c3031b6c0a4b902100b14309450c1d14000c5e00316400c520071470b450002d7802b5dc28d3401b4a006d1801b45c0c97400a5a00295800a5500693802a4d0068f400a3a0028d800a350028d3081397904c6e3129768487060393080c6da0292e008401b5000295002c50c1118000c5c00b14303360002d7001b500029a2f826000295000a54 16 65535 7 127 11 2047 22 4194303
def cc_36_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb082b001ae83ae01ac83a78a7cd66e9c474f468146804680450333a332822e092e002e00211a2081208020801c091906178317011681079e0701048501860003 0xc54002d1000c540031516503801e0d000c54003151640380160d000d6458c52340144cfc1b33e05c0121333d03ccf00d33b02cce809000c5f00717400c5b00316800c5700315800c5500315000b5f002d7801b5d002d3c00b4e002d3400a5f00296c00a5900295c00a53cc494401a4f00692c01a4900691c01a43c409078723f00a8f78523bdfc8e77a23700a8d76f233b9c8c40095f00256c0095900255c00953b345440194f00652c0194900651c01943a985076c13f00e4f76a13bd904e75f13700e4d7541339e04c66112f8f44ae1612782c48c0085f00216c0085900215c0085371c1440184f00612c0184900611c018436581075103f0120f74f03bd240e7440370120d7390335880c54702f48c0acfc0273c408ca901f21406c5e01714c04c00c5e00314800b5e002d6800b56002d4801b4e00ad3400a5900a94402a4d00691400a3d0068e400a350028c40393d01a4e40393501a4c40292901a4840483d01e0e40483501e0c40282901e08400c5f00317802c5d002d7c00b5b002d5c00b53006d3c01b4d00ad2f37349006d1c01b4500ad0c02b4100296c00a5a00296400a5700295800a5300a94400a4700291800a4500a8fc02a3e0068ec01a3700a8cf0e23200257c0095b00255c0095300a53c0294d00a52c0694900a51c0394500a50c0294101a4fc0193b0064dc0693300a4bc0292b00a4a40292700a48c0692100217c0085b00215c0085300a13c0284d00a12c0784900a11c0484500a10c0284101e0fc0183b0060dc0783300a0bc0282b00a0a40282700a08c0782101a07c0681b01a05c06813002d4000c50cd05033304000317800c5d006d7801b59006d4b0d351c2cd4002b4dcd4d2b3234600ad173025d00696801a5600695401a5400a93401a4a00691801a4500691000a3e0028f401959a945463c1398284c72612979848401859654145220393c00c71f02931008400b50006953305600031a002c60c28d4000b4c002d0001a58bdc94001a4400317800c52002d7800b5a002d5800b52006d3af734d006926fd2410028f400a390068d400a3100e4f72e13900e4d6a41318ec4a6091210120f72d0390120d5940314840a4ef0210028d2f735c006d530126ccac93001a3cca84a006924ca40a00782482090006a3c77c8c00094800250003934c24d4001a580065600193800a0d000c59c9914406b4ec20d0800a5e00294801a4a00691806a3e01a8c80095e0025680095600254b2514e00652801946a905080093e0024e8029360024c80692e77c4b4068291480840481dc900640481514004400a3477c8e006a3401a5b32214c00e4f0ee14001e4f0bc130002120008400120d30735000656001858 16 65535 7 127 11 2047 22 4194303
def cc_36_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf62f60f22e85e42e02de1d83d61d03bcab82b42a86a6192a9208c38c08637e44ba4813e53c132516e1220e20e0045002 0x6924016050069240160535e230d744f006924d700c00581400315000b5400315000b4400315000c54a084e00693400315000c549e84e00593400359281248d6c9135a16cd645700394cd604f357134d580635501400315000b5400315000b440035935336cd48d734a34cd4012004844d040d000d6472c5819a150d40531631400021a001860002160008500121134e12800e490b2028d304f002934050060b403c00a0d01502c00e0900095e0025480194e0065092513a3f44d88712a17c4980085e002168008560021480084e0021280184600210b4d03e00a0e8028363c80cb4b02e00e0a80382615008b4a01e58c07400c54003151ca0506641000483cd0c0c000c54003151c90506601000483cd080c000d640031a001c6000716000c50598d334824cd1c9034614cd14501c806065c1400483cd000c0078240160500782401605343230d084c34103c01e0900581400315000b54 12 4095 5 31 11 2047 22 4194303
def cc_36_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b0c3161430057273901c04dc2692b389944c81611b005746a6a511278924c9013e51f00ec66e43701a0c6b4321142898438a00e 0x315000c54cd09431324000a8f37823000315000c54ccc9431224000a8f37723000359000c6800718001c58003142f634ccc89831125000a8f376230df85337d140df01337b04001a4900782401a49007824de48f37813001a4937703001e09000c54002d5000c54002d1000c54003152f123801a8d000c54003152ea23801e8d000d64bd4d2376344dd49b37425c00a93373128dc849371028dc009000c54002d5000c54002d1000d64db8db36d35cd9cd336b14800e5135d134003592d1260aa89436b24ca049000096800658000958002540039447544a369028012091d613c00a4d0140180120536603c00a0d01502c00297800a5200693801a428fc8ea172360025780095a002558009520025380094a00651800942da04f80293a00a4da0c132d9c4ba8112d2ac0b461025012077650190120545401100315000c54b40542a914000e4f35e13000315000c54b3c542a814000e4f35c13000359000c6800718001c580031428334cd8c93362240b38582a715000e4f35b130d8413360040 13 8191 5 31 11 2047 22 4194303
def cc_36_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1b8b515e6b8322a02400746e81a181a 0xc54002d5000c54002d1000d64e24db38835ce10d338624800a9137923400359335360c50d438634cbd4d0000a6800698000a5800294002a447544a0039242c80a0048247584f383018012050b403ce040b003824002d7800b52006d3801b4200297800a5a00295800a5200293800a4a00691800a42e108faf523d98c4f61913500e4b78212900e4960c1215240f4ff0350120b780029012094f2021 11 2047 5 31 11 2047 22 4194303
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_28 (Nat.sub p 896)) (cc_36_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_36_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_36_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_36_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_36_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_36_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_36_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_36_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_36_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_36_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_36_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_36_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_36_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_36_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_36_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_36_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_36_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_36_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_36_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_36_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_36_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_36_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x3886d9c435cce51ff0cd3339477c023ee0c0c7004a781059c0029ce51cef65337b281bd84cdec206728df77479bb930ddc186e0d13704d9b825cdc0946e049370051b8024ce519edadb36d6b99c93fdad266724ef69051b293ed94976cc0f3650339c939d81266c090360099b0040ce49beb88c35c279ae030d55226aa5b3552b9aa93cd549a6aa063550299c933d49b66a4d733907fa814cce41de9c4a34a07da613cd281769407b39073a2a4cd152068a533452819c837d05186824c3410799d144ce8366741733a0799d034ce8166740933906600b43cdda480293f3269599940ccc20664d1b1a8a398560c6927e5a4e72d0738d24eca5266524a3290518d243c6895e491472429d92019c6894e445331a2478d02bc7628e3a13b1d05d8d029c6c2663408c014878b35ec5d1ae2c9480147f88b4ac48a06241031168d6ac52c3d22daad7b0dac16ab53c1a2860cd37098a183139c1e2860c0e6d56a581c60c0db05aa97eff4a37f949bfc24daa97afa4b97d24cbe8945f40a2d54a77425dba126dd08fae847b7412aba094dd04a2f127974126bb8945dc492e805574029ba0145d24f2e903174026b55295aa4aee18a572450b85a95c257ae10336a929b7ca65aa48ed50576c452b6e285b0d4ad80bd6c02eb5414dac132d504600a33b4da480253ece49567a40b3c2059c91ab08a364d60b249c595142c926958343b1eb056053ec447362039ac0a7580532c027960018ac0a1d604feba8a35d24eae9215740a6b027d5c13cac099d6006eb38a35984eacc1f560066b107958013004a1d58d7aad26b561520049fd4e92aa848154040a9d234cb14aa2ac151138a8e285444d2656a7501459952f53d582654a74bc50a5d26d351429747d4c450a5c14cca94a948c14a260994afd20926902a348049994af5165728b2994593ca2c0c4ca54e792bb3c94d9e49f4f24f6792793c9359e4975044d27925b3f93c9fc9a4f206a790333c8189e81e4f40b27902d329529949fce314a714bd38a529ce284e254a710533293e9bc9e4ca4ce65037344529ae284d094a680bd3403e9940cccc0f26502600933989a44c4912418a72fb5197da4c8297a5b8a52db5e96da948293a558a32c450955274aa53a5524b2095293a294a4d424e4bd2715e938a949c4964128522b43929a0c944fa4528523342918a748c50a452652082890d1c484d0e410480092f8f92447c5121d8a71d4518e9a74744da1d6a51ac528d5af46ad4a3526d0eb428c1a8c60d26316a118232874af45514a2a6bd153528ae2845494a1d29d10b43899a0c4c8fa21485113428892744490a214650e81887c9c43cd0e1d0280092b85da44348f2174910c13c85ca441d14e148a30a24e839a941f14a0f4bd0802883d2941cd080124f0614873e29c111460869d0423a73da940714a036bd01b5280d1d39ed09fb8a2ff4507fda03fc8d1fb684fda4e7ed1eb9e949f28a4fb4507dda03ec8d1f26a4f925e7c9293e48f5cf484f81387a1a1bdad05ed47cf42427a5a13d2939e9484f423273d1a3bd145e58a0ef34278e283bc909de29cef13d77896bbc065cf2a4e845276e283a0d49d98a0e8252740af3a84f1d4258ea018740a93a04f5d025ae801973ca100248dcd6920084f720a5392901c9280e414668228b87581c3070e245070c1a340d0dbeac0df0286fe2837c091a0486d02336eeb034013db8472dc13968027368131b4078da02c68021b400fdad8a2d6a4e6b52135a4c5ad252d003e6ac163400cda005ed1c5168d19346539a3284d193e68c993400b9a1058d002300421b38d799d06ace0520041fb2e52998480cc14065ca329714992ac0c903864e283240d14b6a6c6d606341431d1418d048a5a5352d19b141154b2bcc456052ca9b031418129ac24506049f3051418125ca59525fa302fc5814b0bebd2495e8a4af41454b0bcba85c5d4262ea0f175058a585358c2eac61356307cb183d58c1e2c60d56305cb583c5ac1a2c60b563058b403c58c12ac607964068b202458c0ea961494b07ead4525692f2b49495a262ad12956e282b41494b07cac02c52c19a960bd4e8a4a7232538af29c5494e27ca713253e2829c1494b05ca602c52c118020cd48690a424449e29a8ad454569293a5e50629282d79416a493a4e4fda1a4e4a13d2709e34349c92267145398a099a4e4dda0a664a1350309984e4cc12a4e149288a4983504a12f25cd0928250960184a02f2544a1280a49402549c210020bd242909204440e29a411452069c9003640da92371491b6bc8db5246c1b206d09166a28b34945da822c8c9030bc88452441af220d49118a08825240c2720ed0d0c6828623e41d21210d090849c8424241d192060b1050708234340c120020acfd6908023c3f5241fc0f0fd0907a4533ea289f4938f46a47ac523d52f1ec4a0f54a47a342004139e4120ad8a6774513b9a71dc4e8ad6a474c523a5af1d2d48e927456b42395261ca4a0e505056a53385261c24a0e105056a43366289b9140dd6806e134365a11b2538d927a56952342291a9140d56806a134341a91a0578d02a46813d2b4a119c0e0c668665b4132d1f18c908c768463a4e31d2118c8c8ad2685e45130e28178d08c18a05e1422f0271780f4bc05c5e01d2b42915d148b98a0573522de2815c548ae0bc5903c2c816164070ae0a45703d2b81715c074ad084008232a924154510898a653b5129da4912578a38a451b5e28da9112538a16864493c27c9c13cd0c892684ac5126e2812a538996824a93c25c1612a1389502a4485222a29124d408a2bc483422289e11c0b08a0bc4613c22829114054890840081f218a410c110658a64145120927104098654a43ec521f52f0fa9487d04c32a421e1a88f0d24796a03c1321942f0e5148726bc393521ce280e45486509c34b431b9a08dc4f869284353421a8a70d4508692643283c19c1c0ccd0c650680081b17d240c44b05f2903002c17c240ad14c5c8a22e14e159290af148572bc2c13c15ca90ac9080102e2a04800a298a08e05027028038009a98988e04c27026038009a18911444849c2412a00929087148434bc21a5210c950049083b8a21f4500fda007c4903b4841d94e0ec96804548328a41b4500dda006c490324a41915e0c8a90644b402284180380a1a185ad042d27c141420a5a105253829284141320089203d144258a00f24208e2803c5081e09c0f03e0781683c074020a40845206e28020948198a0081520402f0280f0140580a01c040290200f81005a0801d00821006d480368401a5200d21006548032840185e01c260061480309c0205c00c210040c8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 906 bds_36 (dagTraceF m_36 s_36 8 f_36) (cur_36 0) s_36 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 224 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_7 : treeBlockF 224 256 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_8 : treeBlockF 256 288 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_9 : treeBlockF 288 320 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_10 : treeBlockF 320 352 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_11 : treeBlockF 352 384 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_12 : treeBlockF 384 416 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_13 : treeBlockF 416 448 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_14 : treeBlockF 448 480 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_15 : treeBlockF 480 512 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_16 : treeBlockF 512 544 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_17 : treeBlockF 544 576 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_18 : treeBlockF 576 608 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_19 : treeBlockF 608 640 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_20 : treeBlockF 640 672 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_21 : treeBlockF 672 704 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_22 : treeBlockF 704 736 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_23 : treeBlockF 736 768 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_24 : treeBlockF 768 800 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_25 : treeBlockF 800 832 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_26 : treeBlockF 832 864 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_27 : treeBlockF 864 896 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_28 : treeBlockF 896 906 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nj_36_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_6 (fun _ h1 h2 => treeBlockF_at nb_36_7 h1 h2)
theorem nj_36_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_7 (fun _ h1 h2 => treeBlockF_at nb_36_8 h1 h2)
theorem nj_36_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_8 (fun _ h1 h2 => treeBlockF_at nb_36_9 h1 h2)
theorem nj_36_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_9 (fun _ h1 h2 => treeBlockF_at nb_36_10 h1 h2)
theorem nj_36_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_10 (fun _ h1 h2 => treeBlockF_at nb_36_11 h1 h2)
theorem nj_36_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_11 (fun _ h1 h2 => treeBlockF_at nb_36_12 h1 h2)
theorem nj_36_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_12 (fun _ h1 h2 => treeBlockF_at nb_36_13 h1 h2)
theorem nj_36_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_13 (fun _ h1 h2 => treeBlockF_at nb_36_14 h1 h2)
theorem nj_36_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_14 (fun _ h1 h2 => treeBlockF_at nb_36_15 h1 h2)
theorem nj_36_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_15 (fun _ h1 h2 => treeBlockF_at nb_36_16 h1 h2)
theorem nj_36_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_16 (fun _ h1 h2 => treeBlockF_at nb_36_17 h1 h2)
theorem nj_36_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_17 (fun _ h1 h2 => treeBlockF_at nb_36_18 h1 h2)
theorem nj_36_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_18 (fun _ h1 h2 => treeBlockF_at nb_36_19 h1 h2)
theorem nj_36_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_19 (fun _ h1 h2 => treeBlockF_at nb_36_20 h1 h2)
theorem nj_36_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_20 (fun _ h1 h2 => treeBlockF_at nb_36_21 h1 h2)
theorem nj_36_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_21 (fun _ h1 h2 => treeBlockF_at nb_36_22 h1 h2)
theorem nj_36_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_22 (fun _ h1 h2 => treeBlockF_at nb_36_23 h1 h2)
theorem nj_36_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_23 (fun _ h1 h2 => treeBlockF_at nb_36_24 h1 h2)
theorem nj_36_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_24 (fun _ h1 h2 => treeBlockF_at nb_36_25 h1 h2)
theorem nj_36_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_25 (fun _ h1 h2 => treeBlockF_at nb_36_26 h1 h2)
theorem nj_36_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_26 (fun _ h1 h2 => treeBlockF_at nb_36_27 h1 h2)
theorem nj_36_28 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := block_join nj_36_27 (fun _ h1 h2 => treeBlockF_at nb_36_28 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 906 (dagTraceF m_36 s_36 8 f_36) cur_36) i = true := nj_36_28
theorem lb_36 : LowerBin m_36 s_36 g_36 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xff00ff00ff00ff00
def s_37 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_37 : Nat := 0x100170017001700
def ep_37 : Nat := 0x1600000000001600000000000000000000000000010006000600060001001200120012000100140014001400
theorem epk_37 : ep_37 = edgePack 0xff00ff00ff00ff00 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_28
theorem sub_37 : ∀ b ∈ bds_37, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 7 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffff0000ffff0000
def s_38 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_38 : Nat := 0x117000017170000
def ep_38 : Nat := 0x1600000000000000000000000016000000000000010600000606000001120000121200000114000014140000
theorem epk_38 : ep_38 = edgePack 0xffff0000ffff0000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_28
theorem sub_38 : ∀ b ∈ bds_38, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 7 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xff0000ffff0000ff
def s_39 : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def g_39 : Nat := 0x100001717000077
def ep_39 : Nat := 0x1600006000000000000000000000000000000000010000060600000001000012120000220100001414000044
theorem epk_39 : ep_39 = edgePack 0xff0000ffff0000ff g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_14, s_14, 4, g_14), (m_0, s_0, 4, g_0), (m_15, s_15, 4, g_15), (m_1, s_1, 4, g_1)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_2
  · exact lb_3
  · exact lb_14
  · exact lb_0
  · exact lb_15
  · exact lb_1
theorem sub_39 : ∀ b ∈ bds_39, 0xff0000ffff0000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x892c8881870386817a987a0178837801780077816b986b016a816982658865016402630263006300628162015f855f805f805e825e0152183bad14ce00a80001 0x5069e2734b121a387cd0c0549e02a4b0152380a90c0547e02a3b0151b80a8cc0129e0094b004a380250c0127e0093b0049b8024cc0125e0092b0049380248c0309e0184b00c2380610c0307e0183b00c1b8060cc0305e0282e00c1680207c0103a0081b0040d00205c0102c018150180a00204c038a81634000d28016140036b801c5e00e2e874d74386aa06b4d0d9a481ad142a68201a5900d288069340349201a4500d208025340129200945004a08161640b0a20384d0142480e1140508201b440b1a00069400b0a001b480b22a065168308ac1735e025ad012d582a6a401b4e00da68069240348201a3d00d1c8068d4034620093d0049c8024d4012620584902c2080e0f4050720383501418830090160480f34004812038d00054b801a5000cae044540070b805850040120180901e280050240722a0100900e460062300291800a530142800184c0482001c4c00c060053440611f82c8ec1046e042330149f80a4ec0526e029330149780a4ac0524e0292300c1f8060ec0306e0183300c178060ac0304e0182300c0f80206c0102e00813099a7848d2c2068e0d34300d2780692c0348e01a4300d1f8068ec0346e01a3300ca780652c0328e0194300c9f8064ec0326e0193300c978024ac0124e0092301c2781612c0708e0584301c1f8160ec0706e0583300c178060b4030560182a00c138060980704a030240041180207c0303600817004098c517c5e8b62d45714a29806d7c036b601b5700da9806d3c0369601b4700da180297c014b600a570052980293c0149600a47005218028fc0147600a370051980e57c0b2b60395702ca980e53c0b2960394702ca18064fc0327a0193b00c9d0064dc0326c039350f09a0024bc01256009270049180617c340bc0185b00c2d00615c090ac0185300c2900613c2809c0184b00c2500611c0d08c0184300c210060fc0307c0183d004178020b80105a0082c004158020a80104e0082600c12808090010460082200c0f80a0780303b3c34f9d1a5cd0d1e02686fb24f7c925bdc91de2486ea23f7411db988ddbe4660094f004a580251c012860093f0049d8024dc012660092f0049580249c01246ce04f61825ad811d460869103f4301d9e40dcca0665602f238158cc09c020460081f0040d80205c010260001f 16 65535 7 127 11 2047 21 2097151
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb01ba3b7406c84d9017e6afc05d84bb016e1274d27ce4f008c251801e89380a4c4884290011e042c205408a0112042204244040105060a001008004 0xfd59025b43b3600d6b0dcd4015a63e34805688d4d000d2402a440b0900e110f81002b440d4a80a9101c223c459768a20ad7415aa82a5e054bae8938352506a466a484068f8151d02a36034640256404a88092d012520249404908385d070aa060b41c1481825070420ad10252a02a44070880a8d004940192403048e1179ba2902b4d0568ad8978252d04a566a4a40a938152681a3e054740a8d80d190094901282024b4049480925012420e1341c228182d07052060941c10c545f868b70515dea2982b5f056bc0ad6c25ad02b57056ac0ad4dc9a902b4f0569c0ad2c35a502b470568c0ad0da1a102a5f034b60a95c0d2982a4f034960a91c0d2182a3f0547c0a8f404af8095b012ae0254c04a78094b0128e0250c049f8093d01276024e4049b8093501266024c404978092d012560249c049280923070be0e16c1c2b838530709e0e12c1c23838430307e060f80c1e8182f0305c0a0ac141481823030440e084f0100081f0103602068040b8081601026a04d0e836048640d0b806161902a01850010584c091389a1905c0d0a8121300c243004403080020b0901202a5c032b8025401c2e25024588a00adb00db001a6c014c00e5b02cb0241345c0d8061a0243201860380b812150c026068440105840091109a1604c56088020b0701221024568a88009162b21f1342a098061215022018400105834090600a0b01446680280500c2622340054b8989400cae009504a0b806140400a0701446480840d0280a21344448a8060e1001a04014 15 32767 7 127 11 2047 19 524287
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a809a80970797008c168c008b8180965b4b5b005904590057045602508b508050804d074d004216420041813696114b11000d870d800a070804020c01810003 0x5e564036900ad12c12601a48ba488069000e2f01c5d0d69b6cd2435a2d8341034b2069440d2681a490348a0690404a6809490128a025041c2e838550509a0e1241422838410347164d7825ad04b56b06a406d380da681a4903482068f40d1c81a3503462024f4049c80935012620e1341c228283d070720a0d41c18e345fc28b77d15ee22981b5f036b606d5c0da981b4f0369606d1c0da181a5fb44bc0696c0d2d01a57094ac0694c0d2901a4fae49c0692c0d2501a470d48c0690c0d2101a3f0347c068f404af8095b012ae0254c04a78094b0128e0250c049f8093d01276024dc049a809330125e024b40495809290124e02494049180921070be0e16c1c2b838530709e0e12c1c238384303076060e81c1c818370306c060cc0c18818270304c0a094040f8081b0102e0204c342e02858aa0a80a140242602848a60880a1000d280385c9e8a00adb00db001a6c014c00e5b02cb05106c050d01219014304f5640b2900e5124826028489c0880a100162f02c5d0d69b30d2435a2c9341054ba0a954152681a490548a0690404a6809490128a025042c2c858510709a061241c22818410307128d7825ad04b56926a40ad3815a682a4d0548a0a8f40d1c82a3503462024f4049c8093501262161242c208383d030720e0d40c18d445fa48b74115e6a2982b5f036b60ad5c0da982b4f036960ad1c0da180a5f014b60295c052980a4f014960291c052180a3f01476028dc05198395f0b2b60e55c2ca98394f0b2960e51c2ca18193f0327c0e4f4149b8293503266064c804978092b012540249c049300923050bf2c178142d8285a050ae121581429828520509f2013814258284a0508e1a1181421828420506e0a0d8141a8082f0105c020ac0415008270104c0208c04110181f0303c0607415ae46358056a81ad4035a4383405004012da1e1b002b4c886900ad1025a027020808a0068c13018048207e8a00adb025b402b64846c00a9b00d300196c012c00e1b02c30240204606012d6201a822020 16 65535 7 127 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x91049002900090008a0c65c961095c895c80598659805588548254804e8c4e804c844888438a3e8a3e803d823d013d00301a0acb0a800884088006840582000b 0x3c6c02c6802c647f46006a5402a4404d687d56002b5c01b507c25c01a5803a5401a507b24c06a44058280382403c5f03c5e03c5b04c5a03c5703c5603c538545206b5f06b5b06b5706b5303b4f03b4e05b4d8325f8025b7e2577a25303a4f02a4d03a4b01a4903a4702a4503a4301a4106a3f06a3b06a3706a330095f0095b00957009530094f0094d0094b00949009470094500943009410093f0093b00937009330092f0092b00927009230385f0385b03857038530384f0384e0384d0383f0383e0383b038390383306832038310382f0382b03827038230081f0081b00817008130695405948039446a06c048640384c05848038440484006d6405948039446906c048640384c0484803844058406806c048640285c05858760540285005938039340184c028440183c058387403401830048540284406c6c724600396c059607106c0286802864058606705c048540183c028340183c058386f0340183005948039440284c0184801844028400183c0283406c540695405938039340184c028440183c02838028340183005c5e03c5d03b4d06b450485a0485603846058450383e0383d04c5400b5401c5405c5e05c5d6a3596935104b4d03b4904b4503b416825d6725502a4d01a4902a4501a410095d009550094d00949009450094105859058510384d05849038450584106c5f7845b06c57774537535f7335b703576e3536d34f06b4b06b476c34300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330395f6b15e0595b0395705953059520394f0394d0594b0594a0394706946039450393f0593b03937059330092f0092b00927009230585f6605e0585b0485a058570485605853058520384f0384e0384d0583f0183e0583b0283a058370283605833018320082f0082e0082b0082a008270082600823008220581f0581e0581d06a5c01a586425401a5004a4c01a486224401a4002a5c048505e45002b6c01b606026c01a6804a6401a600196c009600386c05860 16 65535 7 127 11 2047 20 1048575
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e968e808c848c808986898086868601860083067f087b08760a50cb50804d864d804b844b804b8048864880448838981449061c060003060300030000060000 0x3c5e03c5da03599f35104b4d05b4904b4505b4102a4d01a4902a4501a410094d0094900945009410385d038550384d03849038450384102b5c03b589d35402b5003a4c01a489b24401a4005828038249936c02b6802b6403b600386c0586001b449725c06a5403a4c01a489624401a4001b4c02b4801b4402b4001a4802a44058380383401b4802b4402a4c01a4802a4401a40058280382403b5a04b5605b4e03b4d0385e0385d0584a06846038360583506c5fa245b06c57a145303b5f9e35e03b5b03b5a03b5704b5603b5303b5203b4f05b4e03b4d9c25f9a25b98257952539424f06a4b06a479324303a3f02a3d03a3b01a3903a3702a3503a3301a310095f0095b00957009530094f0094b00947009430093f0093d0093b00939009370093500933009310092f0092b00927009230385f0385e0385b0385703853920520384b0684a03849038470384603843038410383703836038350382f0382b03827038230081f0081b00817008130285c0585890054028500183c028340183c058388e0340183006c6c8c4608b06c02868028640586005938039340184c028440183c05838890340183005c5e05c5d06b5d06b5503b4d04b4903b4504b4102a4d01a4902a4501a410094d00949009450094105859058510384d0584903845058410683e0583206c5f06c5b06c5706c538f35f8d35b8a3578835306b4f06b4b06b4706b4300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330395f0595b03957059530394f0694e0394d039470394505943059420393f0593b03937059330092f0092b00927009230585f8705e0585b0485a058570485605853058520384703846038450583f0183e0583b0283a058370283605833018320082f0082e0082b0082a008270082600823008220581f0581e0581d06c5d06c5503b5e03b5d04b4e05b4a05b4604b42822597d25102a3d01a3902a3501a3100959009510093d0093900935009310385d038550384e068420383d03839038350383102c5c8445803c5402c5002a4c01a4004d68825608125c01a5803a5401a50 16 65535 7 127 11 2047 20 1048575
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x90808d868d808b848a828a808a80848c60495b89570953084e0a4e004b064b00470846024600400c40003e043e003d023c813c802f9a0a4b0608018901800003 0x6c6cbf460be26c01a6803a6401a6002c6c03c6802c64bc46004a5402a4406c6cba46002b6c01b60b926c01a6803a6401a60b825c04a54058280382403c5f03c5e04c5d03b5f06b5d03b5b03b5903b5703b5503b53c235104b4f04b4b04b4704b4303a5f02a5d03a5b01a5903a5702a5503a5301a5104a4f04a4b04a4704a43c023fbd23bbb237b72330095f0095d0095b00959009570095500953009510094f0094b00947009430093f0093b00937009330092f0092b00927009230385f0385e0385d0384f0384e0384b038490384304842038410383f0383b03837038330382f0382b03827038230081f0081b00817008130496405958039540385c058580385405850a804c0684404d640594803944a705c068540384c05848038440584005958039540285c0185801854028500183c0283404c640496405938039340184c028440183c028380283401830a605c068540284c05848b10440284005938039340184c028440183c05838af03401830068540284404d68ad5600395c05950ac05c028580285405850a504c068440183c028340183c05838aa0340183004c5400b4401b44a845ea745203b5e04b5a04b5603b5205b4e05b4da624da524502a3d01a3902a3501a310094d009450093d00939009350093105849058410383d048390383504831b545f04c5b04c57b4453b335f04b5b04b57b2353b034fae34bab347a934300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330395f0395d0495b0495a0395704956039550394f9214e0594b0394705943059420393f0593b03937059330092f0092b00927009230385f0385e0385d0584fa404e0584b0584a058470684605843058420583f0183e0583b0283a058370283605833018320082f0082e0082b0082a008270082600823008220481f0481e0481da046c04c6403b4c04b4805b4403b40058380383406d649f46c04c6403b4c05b4804b4403b40058380383404c5400b5403834 16 65535 7 127 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9788930993009183869682887e887e807c847c807986798076867601760073064dcb4d804a864a8048844880488045864580418835981149031c030000060000 0x3c5c05c5805c5403c50dc35806b54058480384404c64db45806c5403b5c05b5805b5403b50058380383404c5400b4403834dc45edb45205b5e04b5a04b5605b5203b4e03b4d02a3d01a3902a3501a310093d0093900935009310384d038450383d03839038350383101c5c02c5801c5402c5001a5802a54058480384401b5802b5402a5c01a5802a5401a50058280382403b5c02b58d735402b5003a5c01a58d525401a50058280382402c5cd345802c5403c500384c0584001c54d126c04a6403a5c01a58d025401a5003c5f05c5e03c5dde35f04b5b04b57dd35303b4f03b4d03b4bda34903b4706b4503b4303b41d925f04a5b04a57d825303a4f02a4d03a4b01a4903a4702a4503a4301a41d623fd423bd2237cf2330095f0095b00957009530094f0094d0094b00949009470094500943009410093f0093b00937009330092f0092b00927009230385b0485a03859038570385603853038510384703846038450383f0383e0383b03837038336b0320382f0382b03827038230081f0081b00817008130284c04848cd044028400183c028340183c04838cb0340183004d68c9560c805c02858028540485005938039340184c028440183c04838c60340183004c5a04c5604b5e03b5a03b5604b5204b4e04b4d02a3d01a3902a3501a310093d0093900935009310485e0485205849058410383d05839038350583104c5f04c5b04c5704c5304b5f04b5b04b5704b53cc34fca34bc7347c534300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330395f0495e0395d039570395504953049520394f0594b03947059430393f0593b03937059330092f0092b00927009230385703856038550484fc404e0484b0484a048470684604843048420483f0183e0483b0283a048370283604833018320082f0082e0082b0082a008270082600823008220481f0581e0481d04c5a04c5604b5e04b5a04b5604b5203b4e03b4dbf249ba24102a3d01a3902a3501a3100949009410093d0093900935009310385e048520384d038450383d038390383503831c136c02b6803b6402b6002a6c01a60 16 65535 7 127 11 2047 20 1048575
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdac06d00f522d83cbbbcc54d268a3920c98e04c5e262f01168284cd3912dc010db896dc03680d9e2cca0a5265a6260e892661c20e48f4247112338a19c00ca084b34004b 0x131500168802a347f22f3f5148036bc04b5a025ab006d480569c02b4d0152680a9140547a01a390151a8068c40127a009390049a8024c40707a0583901c1a8160c4038be01c5e00e2ec00d7c096b604b577f9a980ad3c0569a02b4b7e1a480ad1c0d68a02b43015a080696c094b401a590152b80a958034a601a510152380a9180548a02a3f0151f0068ec0546e01a337191900257c012b600957004a980253c0129a0094b004a480251c0128a00943004a08024fc0127600937004998024bc012560092700491b6417c090b6048575982980a13c0509a0284b02c2480a11c0708a0284301420a700fd1e076830373a8198060bc050560282700c1180207c010360081700409813168098ac04b5e015ad00ad58096a401b4e00da6812978034a401a4900d208068f40347201a3500d188024f401272009350049880e0f40b0720383502c1881317c098b604c5702629806d7c096bc01b5d00dab806d54036a601b5200da7806d2c0368e01b4300d2b80a958034aa01a4f7d12700692c0349401a470352300690c0348401a3f00d1f0068f4012be0095b004ab80254c0129e0094b004a380250c0127e0093b0049b8024cc0125e0092d004958024a40124e0092500491802484090be0485b0242b81214d3409e8d04b400239cc10c0307e0183b00c1b8060cc0305e0182d00c158160a40304e0382500c118060840103e0081b0040b80204c098b404c56025af006d68036ac04b52015a700ad34054bc04a520152680a9140547a01a390151a8068c401292009410049e8024e40126a00931460249c81040707a0583901c1a8160c4038be01c5e00e2e80ad7c0d6ba02b5b015ac80ad5c056aa02b537c1a8812d3c0969604b47025a180a97c054bc02a5d0152780a9380349601a4900d218129080348202a3f00d1d80a8dc034660095f004ae80256c012b200957004aa80254c012a20094f004a580251c012860093f0049d8024dc012660092f0049580249c012460285f01c2e80a16c050b2028570142a80a14c0b0a20484f0242581211c090869803f4501d9f80dce00660182f0141580a09c030460081f0040d80205c0102604b6400dac00ad50054b801a580152a006941e849806a44026b2006d2005688f325c0352a00a9300349002a4400d2001315001688f445e79a2900ad78096b404b56015a9006d380369a01a4900d208068f40347201a3500d188025340128a0093d0049c8024d4012629704d3d82280e0f40b0720383502c18bd917c098b604c577aa29806d7c036ba01b5b00dad006d5c096ac01b5500da7bacd380369601b4700da1806d08034be02a5e00d2e80693de449c01a4b00d2500691c0d48c01a4300d210068fc0347c01a3d004af80256c012ae00953004a780252c0128e009430049f8024ec0126e00933004978024b401256009290049380249401246009216c02f81216c090aeb20534a827a2012cf408e6e04300c1f8060ec0306e0183300c178060b4030560582900c1380e09403046018210040f80206c0102e00813772360131900569801b4800da200ad000347002a34036b23b51b0098c802b4c00da4006d100568001a380151a013150016a802a340162f00b175dc6b2ed351025a6806d240968a01b410152e80a9540549a01a49015228069040129a00949004a28025040709a0584901c22816104056b404b5600da7006d34054bc01a5d00d2501a9180546c01a350362fbc116c0d8aeef453015afbb0d78056b602b5a015ab812d58056a602b5200da7806d380369a02a5f0152f00696c054ae01a537592900692c0d49401a490152380a9180348601a410151b80a8d80546a0095f004ad80255c012a60094f004a580251c012860093f0049e8024ec01272009370049a8024cc012620092f0049580249c01246d605f6602db0015d600a69404f0342581a11cda0860283f0141e80a0ec0b0720283701c1a80a0cc050620182f0141580a09c030460081f0040d80205c0102601c5e00e2e81ad740d6aa02b4d025a480ad140968201a5900d288069340349201a4500d2081a8f8034640094d004a4802514012820384d02c2480e1140b08206c5f0362d81b15c0d8a601b5f00dad806d5c036a601b4f035a7006d340368e01b4500da1806d08034bee925e00d2d806968034ae04a5600d298069480348e02a4600d228068fc0347c01a3d004af80256c012ae00953004a780252c0128e009430049f8024ec0126e00933004978024b401256009290049380249401246009216a02fb2816d7a0aeae0530342781a12c0d08e0684300c1f8060ec0306e0183300c178060b4030560582900c1380e09403046018210040f80206c0102e008130362e81b154056bc02b5d025a7006d280368c04b420152e80a9540549c06a420151e8068e40546a01a31004ac8025440127a009390049a8024c5920b2ad05101c1e8160e40706a058310162f80b178058b604c5a0162b80b158058a6e7452035af81ad6c0d6ae06b5300da7806d380369a02a5f00d2d80a95c034a602a4f0152700a9340547e02a3e00d1d8068e40346606a3200d1880257c012b600957004a980253c0129a0094b004a480251c0128a00943004a08024fc0127600937004998024bc012560092700491b4817d8e0b6bb0575582980a13c0709a0284b0142480a11c0508a0284302c2081a0fc0d07606837034198060bc050560282700c1180207c01036008170040981ad500369002b44711360129900549801a48015220069000dac801b48015a23849b0094c802a4c00d2400a9100348001c5e00e2e80ad340d68a01a5a0252b00a9180348a02a3e00d1e813150016a801c5e00e2eb88d65c26a204b4d015a4812d140568201a5900d288069340349201a4500d20802574012aa0094d004a480251401282d105d5c02a80e1340b0920384502c2081b17dca8b606c5772229806d7dc66bc01b5b00dab806d4c036a401b4f00da6806d2c0369401b47035a3006d14034bee025e00d2d806968034ae04a5600d298069480349e02a4e00d268068fc0347c01a3d004af80256c012ae00953004a780252c0128e009430049f8024ec0126e00933004978024b401256009290049380249401246009216782fb1416d6e0aea90534982781a12c0d08e6c04300c1f8060ec0306e0183300c178060b4030560582900c1380e09403046018210040f80206c0102e00813 17 131071 7 127 11 2047 21 2097151
def cc_39_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b033602680cb838d151a02300c30686010a0604240017c08f801d833a027400e011c0037816e02dc01b40b5036902d201a00b2835b1423282440009 0x8e91a474d123c8a801a388e11a4a15900369125344709363cc97005498009289089247c0a2360491935c8c2b227cdb1b66b805b4c8a82400e1121c069165648a8a6016500070890f03089ab2016d30070790d030878a2444172180790a03400416418092120490501487a2a4380f210049040148622a4240d2126890a45402c1c4200d20a069053448322a0160e2080691056402ca4434510d20d8a705c01c2642c0f20e0680082c8181201b17c0d8ba04c5b0262d01315c098ac06c559922a01ad7c0d6bc06b5d025a7812d380969aff25f0252d81295dea4a6ef24f0352581a91dc84872f23f0151ecb08ec034732a2370151ac688cc034620095f004ad80255c012a60094f004a580251c012860093f0049e8024ec01272009370049a8024cc012620092f0049580249c01246dd05f0242d81215d680a6a104f0342581a11cee0871703f01c1ec500ec0b0731203701c1ac080cc0b0625c02f268158f409c520460081f0040d80205c0102602c5c00e2c007150058a0fe358035aa0069200548804c647ea2c01b150056b801b5800daa00ad400347002a34 15 32767 7 127 11 2047 21 2097151
def cc_39_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe749dc95b849a42890287c28682854282956280211ad118011010e060e000d810b840b01090409000606050205000304028102800201008300800001 0x1b17e768bc06c5d025ad812d680d6b204b57025ab01ad4c0d6a204b47025a3012d16004be04a5b0252bbd894c0d49e02a4d035258069240d48e02a45035218069040d47e06a3b0351b81a8cc012be0095b004ab80254c0129e0094d004a58025240128e00945004a18025040127e0093b0049b8024cc0125e0092b0049380248dbc0be0485b0242bad414c0d09e0384d034258161240d08e03845034218161040d07e0683b0341b81a0ccc605e5402b228138c408c0103e0081b0040b80204c0d8ba00c5a0262b013154098a804b5e035ae802d380169a02a3d00d1c80a8d4034620093d0049c8024d4012620383d02c1c80e0d40b06204c5f0262f01b174098ae04c5502629813148096ae04b56025aa812d3e7669c04b4d0252f81296c094ae04a537812781a92c0d48ee52430251f80a8f40947601a390251b80a8d40946601a31004af80256c012ae00953004a780252c0128e009430049f8024f401276009390049b8024d40126600931004978024ac0124e009230242f81216c090ae048535102781a12c0d08e780430241f80e0f409076058390241b80e0d40906604831308179480ac8604e2f0230040f80206c0102e00813015a780ad2c0568e02b430152780a92c0548e02a430251f8128ec0146e04a33004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230142780a12c0508e028430241f8120ec0906e048330341781a0ac0d04e068230040f80206c0102e00813025a7812d2c0168e04b4300d2780692c0348e01a4300d1f8068ec0346e01a33004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230242781212c0908e048430341f81a0ec0d06e0683300c178060ac0304e018230040f80206c0102e0081300da7802d2c0168e00b4300d2780292c0148e00a430251f8128ec0146e04a3300ca780652c0328e0194300c9f8064ec0326e0193300c978064ac0324e0192300c2780612c0308e018430241f8120ec0906e0483302c178160ac0b04e0582300c0f80606c0302e0181301da780ed2c0768e03b4301d2780e92c0748e03a430251f8128ec0146e04a3301ca780e52c0728e039430249f8124ec0926e049330349781a4ac0d24e069230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813025a7812d2c0168e04b430252781292c0948e04a430351f81a8ec0d46e06a33004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230242781212c0908e0484302c1f8160ec0b06e0583302c178160ac0b04e058230040f80206c0102e008130262f813178098ba04b5f025af01ad740969e04b4e025a5812d240968604b42035a0cc8d00094be04a5e0152ece4970094b601a590252b80a954094a604a5200d28ce09400949e04a4b0252381290c0d47e06a3b0351b81a8cc012be0495e004aecdc570012b600959004ab802554012a600952004a88025400129e0094b004a380250c0127e0093b0049b8024cc0125e0092b0049380248c090be0485e01c2ecd8170090b6048590242b80e154090a60485202c28cd41400909e0484b0242381210c0d07e0683b0341b81a0ccbe05e5002b208138b408c0103e0081b0040b80204c0168c00b45025a7812d3a6669a04a4f0252701292c0948e04a43025214c08fe5c4772b2379411980253c0929c0094b004a380250c012840093f0049d8024dc012660092f0049580249c012460484f0242701212c0908e04843024214600fe2c07713037880199780bc9e0563f0271601180207c010360081700409cc4d7260ac8ed36c7e9ae006d325a49002a449311a4b95925a69801b400152249c8c256ac801b4c0151e4948c24e6892925c00494490492400511e024918924740924e8a92623c9109247009246469233449222a0068e24446920454 16 65535 7 127 11 2047 21 2097151
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_9 (Nat.sub p 288)) (cc_39_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_39_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xb4f9db4e00b4b9aa5c9aa509a95c9a85c9a85000b4799b4d8145498b5c985648123f96d6496b4c8123b95d648123794a5c8dd64934549323c8db449145491b44912348d924904548d8288e4548eb448e2348d824812338cb5c8c5648103f8ad648a94c8103b89d64810378885c81d64874548703c81944864548183c8445484b4484034818348245482b4482034818248103300b437e35f7e3537ec5e7ec527e34900a4f7d24e00a4b7c35100a477945f7945379c5e79c527924e00a4375c5b75c5376b5976b5175b5e75a5200a3f74a5e00a3b73c5200a377045b704537035e70b5970b517025e00a3367b5f67b536dc5e6dc5267b4967a5f67a536bb5467a3f6aa5467a3b69c5867a376826c6825467a330084f668446234f658346234b645606405c6234763034623436204e0084b5bb5160b6c5ba3f5f4605f26c5ba3b5e4605ba375c4605c26c5c25c5ba33008475245f524535235f52353588445234f578345234b565605605c52347550345234352c5e52c5252a4d52a455204e008434945b494534fb594fb514935e4eb544925f4da444925b4cb6c492574b25c4b244492534924f49243490520083f4805443b5f4703443b5b45c604586c43b574483443b534385e0083b3d452424583d25f40d6040a5c3d25b3fc603d2573dd603da5c3da4c3d253008373345b334533b0543335f3a0343335b38c603886c3335737834333533334f333433315e33b5933b5133a5d33a553305e00833322542bc5f312442bc5b3026c2bc572ed642ea442bc532db492ba5e2c35e2c3522ba4e0082f2a8542445f298442445b2886c24457275642704424453263492405e24b5e24b522404e0082b233581a45f223481a45b213601a457203501f5641f3481a4531d4591d4511d24e1a3521ac5e1ac521aa5e1aa521a34200827190540145f180440145b1706c014571556415c5415044014530fb4f0fb4b12a501285c0fb4711a401045410b44100340fb43011340db5d0db550db490105e0ac5a0ac560ab5e0b4540ab520104e01b4f01b4b0895001b47079400745401b430223f0223b049400484002237031300303002b44022330182401024008230001f 9 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 317 bds_39 (dagTraceF m_39 s_39 8 f_39) (cur_39 0) s_39 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 256 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_8 : treeBlockF 256 288 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_9 : treeBlockF 288 317 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nj_39_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join nj_39_7 (fun _ h1 h2 => treeBlockF_at nb_39_8 h1 h2)
theorem nj_39_9 : ∀ i, 0 ≤ i → i < 317 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := block_join nj_39_8 (fun _ h1 h2 => treeBlockF_at nb_39_9 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 317 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 317 (dagTraceF m_39 s_39 8 f_39) cur_39) i = true := nj_39_9
theorem lb_39 : LowerBin m_39 s_39 g_39 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xff00ff0000ff00ff
def s_40 : List Nat := [0x5500550000550055, 0x3300330000330033, 0xf000f00000f000f, 0xff00ff, 0xff00000000ff]
def g_40 : Nat := 0x100170000170077
def ep_40 : Nat := 0x1600000000600000000000000000010006000006000001001200001200220100140000140044
theorem epk_40 : ep_40 = edgePack 0xff00ff0000ff00ff g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 7, g_32), (m_6, s_6, 4, g_6), (m_13, s_13, 4, g_13), (m_7, s_7, 4, g_7), (m_4, s_4, 4, g_4), (m_16, s_16, 4, g_16), (m_5, s_5, 4, g_5)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_32
  · exact lb_6
  · exact lb_13
  · exact lb_7
  · exact lb_4
  · exact lb_16
  · exact lb_5
theorem sub_40 : ∀ b ∈ bds_40, 0xff00ff0000ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x892c8881870386817a987a0178837801780077816b986b016a816982658865016402630263006300628162015f855f805f805e825e0152183bad14ce00a80001 0x5069e2734b121a387cd0c0749e03a4b01d2380e90c0747e03a3b01d1b80e8cc0329e0194b00ca380650c0327e0193b00c9b8064cc0325e0392e00c9680213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103a0081b0040d00205c0302c008150180a00204c038a81634000d2800a540036b801c5e00e2e874d74386aa06b4d0d9a481ad142a68201a5900d288069340349201a4500d2080a564052a20294d014a480a514052820084d004248021140108201b440b1a0006940052a001b480b22a065168308ac1735e025ad012d582a6a401b4e00da68069240348201a3d00d1c8068d40346202949014a080a4f40527202935014988020f4010720083500418830490162480f34004892038d00074b801a5002cae00a540102480185c088280184900a2480f0400722a0104900e460062300291800e530142800184c0482001c4c00c060053440611f82c8ec1046e0423301c9f80e4ec0726e0393301c9780e4ac0724e0392300c1f8060ec0306e0183300c178060ac0304e0182300c0f80206c0102e00813099a7848d2c2068e0d34300d2780692c0348e01a4300d1f8068ec0346e01a33014a780a52c0528e029430149f80a4ec0526e0293300c978064b4032560192a00c938064980524a031240049180613c030960184700c218060fc030760183700c198060bc01056008270041180607c0103600817004098c517c5e8b62d45714a29806d7c036b601b5700da9806d3c0369601b4700da180a97c054b602a570152980a93c0549602a47015218068fc0347a01a3b00d1d0068dc0346c02a350f11a00657c342bc0195b00cad00655c092ac0195300ca900653c2829c0194b00ca500651c0d28c0194300ca10064fc0327c0193d00c9780a4b80325a0085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c01034008190040c00205c0302c008150100a00204c010233c34f9d1a5cd0d1e02686fb24f7c925bdc91de2486ea23f7411db988ddbe466ce14f618a5ad851d462869113f4309d9e44dcca2665612f238958cc49c022460084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040d80205c010260001f 16 65535 7 127 11 2047 21 2097151
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb01ba3b7406c84d9017e6afc05d84bb016e1274d27ce4f008c251801e89380a4c4884290011e042c205408a0112042204244040105060a001008004 0xfd59025b43b3600d6b0dcd401da63e34807688d4d000d2403a440529016510f89003b440d4a80e9102ca23c459768a20ed741daa83a5e074bae8938352506a466a484068f8151d02a3603464165742caa8192d0525206494149080859010a2020b4041480825010420ed10252a03a440b2880a8d00c920082803048e1179ba2903b4d0768ad8978252d04a566a4a40e9381d2681a3e054740a8d80d190594d0b28a064b4149481925052420212404208082d01052020940410c545f868b70515dea2983b5f076bc0ed6c25ad03b57076ac0ed4dc9a903b4f0769c0ed2c35a503b470768c0ed0da1a103a5f034b60e95c0d2983a4f034960e91c0d2182a3f0547c0a8f42caf8295b0b2ae0a54c2ca78294b0b28e0a50c0c9f8193e0327a064bc0c970292b052520648c0c91029213c2400217c042d80857010a60213c04258084701086020fc041e8083b01072020dc041a8083301062020bc04168082b0104e0209404118081f0103a0206c040b8081501026a08d0e8b6049640d2b80656190aa01950010304c051391a1915c0d2a8125300ca4301440328002060900a03a5c092b8944900c2e00850588a00edb00db005a6c054c0908d170b601968092c806580e0ae04954302981a5100c36008600103040051111a1614c5628802060700a21124568a88049162b21f2342a2980652150a2019400103034050600a0b01446680280500c2622340074b89894128ae01950030b802140400a0701446480844d0280a21344448a8064e1009a04014 15 32767 7 127 11 2047 19 524287
def cc_40_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a809a80970797008c168c008b8180965b4b5b005904590057045602508b508050804d074d004216420041813696114b11000d870d800a070804020c01810003 0x5e564036900ed12c12601a48ba488069000e2f01c5d0d69b6cd2435a2d8341034b2069440d2681a490348a069042cae859550729a0a5241ca2829410109a021240422808410347164d7825ad04b56b06a406d380da681a4903482068f40d1c81a3503462165342ca28393d052720e4d414988083d01072020d40418e345fc28b77d15ee22981b5f036b606d5c0da981b4f0369606d1c0da181a5fb44bc0696c0d2d01a57094ac0694c0d2901a4fae49c0692c0d2501a470d48c0690c0d2101a3f0347c068f42caf8295b0b2ae0a54c2ca78294b0b28e0a50c0c9d8193a05272064dc0c9b01933032620649c0c9303925010be0216c042b808530109e0212c0423808430107e020f4041d808370106a020cc04178082d01056020a40413808250104602084040f8081b0102e0204c34ae02958aa2a80a54024a602948a62880a5000d280495c9e8a00edb00db005a6c054c1445b014b404964052c0061b004304f564054901691248a6029489c2880a500162f02c5d0d69b30d2435a2c9341074ba0e9541d2681a490748a0690414ac829510529a0652414a2819410109a021240422808410327128d7825ad04b56926a40ad3815a683a4d0748a0e8f40d1c83a35034620a52414a08293d032720a4d40c988083d01072020d40418d445fa48b74115e6a2983b5f036b60ed5c0da983b4f036960ed1c0da182a5f054b60a95c152982a4f054960a91c152181a3f0347c0a8f4151b82a3503466068c814afcb15e052b60a56814ab84956052a60a54814a7c814e052960a52814a386946052860a508149b839360526a064bc0c970192d010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b40415808270104a0208c040f8081d0103602064040b8081501026020441dae46358076a81ad4035a4383405024012da1e1b003b4c886900ed1025a027120808a0068c13098029207e8a00edb025b403b64846c00e9b00d300596c052c0904800c36008604626012d6201a822120 16 65535 7 127 11 2047 19 524287
def cc_40_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x91049002900090008a0c65c961095c895c80598659805588548254804e8c4e804c844888438a3e8a3e803d823d013d00301a0acb0a800884088006840582000b 0x5c6c03c6803c647f46006a5403a4404d687d56003b5c01b507c25c01a5805a5401a507b24c06a44029280592405c5f05c5e05c5b04c5a05c5704c5605c538545206b5f06b5b06b5706b5302b4f02b4e02b4d8325f8025b7e2577a25305a4f03a4d05a4b01a4905a4703a4505a4301a4106a3f06a3b06a3706a330595f0295b05957029530594f0594e0594d0593f0593e0293b029390293306932029310592f0292b05927029230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081306a5402a4805a446a16c049640494c02948059440294006d6402a4805a446916c049640594c0294804944029406816c049640395c02958761540295002a3805a340194c039440193c029387413401930049540394406c6c7246005a6c02a607116c0296803964029606715c049540193c039340193c029386f1340193002a4805a440394c0194801944029400193c0393406c5406a5402a3805a340194c039440193c02938039340193002c5e02c5d05b4d06b450295a0495605946029450593e0293d04c5400b5401c5402c5e02c5d6a3596935104b4d05b4904b4505b416825d6725503a4d01a4903a4501a4102959029510294d0294902945029410085d008550084d00849008450084106c5f7845b06c57774537535f7335b703576e3536d34f06b4b06b476c34302a5f6b25e02a5b02a5702a5302a5202a4f02a4d02a4b02a4a02a4706a4602a4502a3f02a3b02a3702a330295f6615e0295b0295a029570495602953029520294f0594e0294d0293f0193e0293b0293a029370393602933019320292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081106a5c01a586425401a5004a4c01a486224401a4003a5c029505e45003b6c01b606026c01a6804a6401a600596c029600186c00860 16 65535 7 127 11 2047 20 1048575
def cc_40_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e968e808c848c808986898086868601860083067f087b08760a50cb50804d864d804b844b804b8048864880448838981449061c060003060300030000060000 0x5c5e05c5da03599f35104b4d02b4904b4502b4103a4d01a4903a4501a410595d059550594d0294905945029410084d00849008450084103b5c05b589d35403b5005a4c01a489b24401a4002928059249936c03b6803b6405b600596c0296001b449725c06a5405a4c01a489624401a4001b4c02b4801b4403b4001a4803a44029380593401b4803b4403a4c01a4802a4401a40029280592404b5a04b5602b4e02b4d0595e0295d0294a06946059360293506c5fa245b06c57a145305b5f9e35e05b5b04b5a05b5704b5605b5305b5202b4f02b4e02b4d9c25f9a25b98257952539424f06a4b06a479324305a3f03a3d05a3b01a3905a3703a3505a3301a310595f0595e0295b0595702953921520294b0694a02949059470594602943029410593705936059350592f0292b05927029230085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b00817008130395c0295890154029500193c039340193c029388e1340193006c6c8c4608b16c02968039640296002a3805a340194c039440193c02938891340193002c5e02c5d06b5d06b5505b4d04b4905b4504b4103a4d01a4903a4501a4102959029510294d0294902945029410693e029320084d00849008450084106c5f06c5b06c5706c538f35f8d35b8a3578835306b4f06b4b06b4706b4302a5f02a5b02a5702a5302a4f06a4e02a4d02a4702a4502a4302a4202a3f02a3b02a3702a330295f8715e0295b0295a029570495602953029520294705946029450293f0193e0293b0293a029370393602933019320292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081106c5d06c5505b5e05b5d04b4e02b4a02b4604b42822597d25103a3d01a3903a3501a310595d059550594e069420593d02939059350293100859008510083d00839008350083103c5c8445805c5403c5003a4c01a4004d68825608125c01a5805a5401a50 16 65535 7 127 11 2047 20 1048575
def cc_40_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x90808d868d808b848a828a808a80848c60495b89570953084e0a4e004b064b00470846024600400c40003e043e003d023c813c802f9a0a4b0608018901800003 0x6c6cbf460be26c01a6804a6401a6003c6c04c6803c64bc46004a5403a4406c6cba46003b6c01b60b926c01a6804a6401a60b825c04a54029280592402c5f02c5e02c5d04b5f06b5d04b5b04b5904b5704b5504b53c235104b4f04b4b04b4704b4304a5f03a5d04a5b01a5904a5703a5504a5301a5104a4f04a4b04a4704a43c023fbd23bbb237b72330495f0495e0595d0494f0494e0294b029490294304942029410593f0293b05937029330592f0292b05927029230085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081304a6402a5805a540595c029580595402950a814c0694404d6402a4805a44a715c069540594c02948059440294002a5805a540395c0195801954029500193c0393404c6404a6402a3805a340194c039440193c029380393401930a615c069540394c02948b11440294002a3805a340194c039440193c02938af13401930069540394404d68ad56005a5c02a50ac15c029580395402950a514c069440193c039340193c02938aa1340193004c5400b4401b44a845ea745205b5e04b5a04b5605b5202b4e02b4da624da524503a3d01a3903a3501a3102949029410293d0293902935029310084d008450083d008390083500831b545f04c5b04c57b4453b335f04b5b04b57b2353b034fae34bab347a934302a5f02a5d02a5b02a5a02a5704a5602a5502a4f9224e02a4b02a4702a4302a4202a3f02a3b02a3702a330295f0595e0295d0294fa414e0294b0294a029470694602943029420293f0193e0293b0293a029370393602933019320292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b0081900817008150081300811a046c04c6405b4c02b4802b4404b40029380593406d649f46c04c6404b4c02b4802b4405b40029380593404c5400b5405934 16 65535 7 127 11 2047 20 1048575
def cc_40_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9788930993009183869682887e887e807c847c807986798076867601760073064dcb4d804a864a8048844880488045864580418835981149031c030000060000 0x5c5c02c5802c5405c50dc35806b54029480594404c64db45806c5405b5c02b5802b5405b50029380593404c5400b4405934dc45edb45202b5e04b5a04b5602b5205b4e05b4d03a3d01a3903a3501a310594d059450493d0293904935029310083d00839008350083101c5c02c5801c5403c5001a5803a54029480594401b5803b5403a5c01a5802a5401a50029280592405b5c03b58d735403b5005a5c01a58d525401a50029280592403c5cd345803c5405c500594c0294001c54d126c04a6405a5c01a58d025401a5002c5f02c5e02c5dde35f04b5b04b57dd35305b4f05b4d05b4bda34905b4706b4505b4305b41d925f04a5b04a57d825305a4f03a4d05a4b01a4905a4703a4505a4301a41d623fd423bd2237cf2330295b0495a02959049570495602953029510494704946049450593f0593e0293b05937029336b1320592f0292b05927029230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b00817008130394c02948cd144029400193c039340193c02938cb1340193004d68c9560c815c02958039540295002a3805a340194c039440193c02938c61340193004c5a04c5604b5e04b5a04b5604b5202b4e02b4d03a3d01a3903a3501a310495e0295202949029410293d0293902935029310083d00839008350083104c5f04c5b04c5704c5304b5f04b5b04b5704b53cc34fca34bc7347c534302a5f04a5e02a5d02a5702a5502a5302a5202a4f02a4b02a4702a4302a3f02a3b02a3702a330295704956029550294fc414e0294b0294a029470694602943029420293f0193e0293b0293a029370393602933019320292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081104c5a04c5604b5e02b5a02b5604b5204b4e04b4dbf249ba24103a3d01a3903a3501a310495e049520594d059450593d02939059350293100849008410083d008390083500831c136c03b6804b6403b6003a6c01a60 16 65535 7 127 11 2047 20 1048575
def cc_40_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdac06d00f522d83cbbbcc54d268a3920c98e04c5e262f01168284cd3912dc010db896dc03680d9e2cca0a5265a6260e892661c20e48f4247112338a19c00ca084b34004b 0x131500168803a347f22f3f5148036bc04b5a025ab006d480769c03b4d01d2680e9140747a01a3901d1a8068c40b27a0293902c9a80a4c40107a008390041a8020c4038be01c5e00e2ec00d7c096b604b577f9a980ed3c0769a03b4b7e1a480ed1c0d68a03b4301da080696c094b401a5901d2b80e958034a601a5101d2380e9180748a03a3f01d1f0068ec0746e01a337191936457c092b604957598a980e53c0729a0394b014a480e51c0b28a03943014a0a704fd1e276831373a8998064bc072560392700c9180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c010360081700409813168098ac04b5e01dad00ed58096a401b4e00da6812978034a401a4900d208068f40347201a3500d188164f40527205935014988020f401072008350041881317c098b604c5702629806d7c096bc01b5d00dab806d54036a601b5200da7806d2c0368e01b4300d2b80e958034aa01a4f7d12700692c0349401a470352300690c0348401a3f00d1f0068f4092be0495b024ab81254d3429e8d14b400a39cc50c0327e0193b00c9b8064cc0325e0192d00c9580a4a40324e0592500c91806484010be0085b0042b80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082d004158020a40104e00825004118020840103e0081b0040b80204c098b404c56025af006d68036ac04b5201da700ed34074bc04a5201d2680e9140747a01a3901d1a8068c5182927214102c9e80a4e40b26a02931004248021040107a008390041a8020c4038be01c5e00e2e80ed7c0d6ba03b5b01dac80ed5c076aa03b537c1a8812d3c0969604b47025a180e97c074bc03a5d01d2780e9380349601a4900d218129080348203a3f00d1d80e8dc034660395f02cae80e56c052b20395701caa80e54c052a20494f024a581251c092869813f4509d9f84dce02660192f01c9580e49c032460085f0042e80216c010b2008570042a80214c010a20084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102604b6400dac00ed50074b801a5801d2a006941e849806a44026b2006d2007688f325c0352a00e9300349003a4400d2001315001688f445e79a2900ed78096b404b5601da9006d380369a01a4900d208068f40347201a3500d18a5c534f628a0593d0149c8164d4052620084d004228020f4010720083500418bd917c098b604c577aa29806d7c036ba01b5b00dad006d5c096ac01b5500da7bacd380369601b4700da1806d08034be03a5e00d2e80693de449c01a4b00d2500691c0d48c01a4300d210068fc0347c01a3d6c0af81256c092aeb21534a8a7a2052cf428e6e14300c9f8064ec0326e0193300c978064b4032560292900c9381649403246019210042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b401056008290041380209401046008210040f80206c0102e00813772360131900769801b4800da200ed000347003a34036b23b51b0098c803b4c00da4006d100768001a3801d1a013150016a803a3401e2f00f175dc6b2ed351025a6806d240968a01b4101d2e80e9540749a01a4901d228069040b29a0294902ca280a5040109a0084900422802104076b404b5600da7006d34074bc01a5d00d2501a9180746c01a350362fbc116c0d8aeef45301dafbb0d78076b603b5a01dab812d58076a603b5200da7806d380369a03a5f01d2f00696c074ae01a537592900692c0d49401a4901d2380e9180348601a4101d1b80e8d80746ad615f660adb0055d602a69414f034a581a51cda2860393f01c9e80e4ec052720393702c9a80e4cc052620192f01c9580e49c032460085f0042d80215c010a60084f0042580211c010860083f0041e8020ec01072008370041a8020cc010620082f0041580209c010460081f0040d80205c0102601c5e00e2e81ad740d6aa03b4d025a480ed140968201a5900d288069340349201a4500d2081a8f8034640594d014a4816514052820084d004248021140108206c5f0362d81b15c0d8a601b5f00dad806d5c036a601b4f035a7006d340368e01b4500da1806d08034bee925e00d2d806968034ae04a5600d298069480348e03a4600d228068fc0347c01a3d6a0afb2856d7a2aeae153034a781a52c0d28e0694300c9f8064ec0326e0193300c978064b4032560292900c9381649403246019210042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b401056008290041380209401046008210040f80206c0102e008130362e81b154076bc03b5d025a7006d280368c04b4201d2e80e9540749c06a4201d1e8068e40746a01a31648acab45440b27a0293902c9a80a4c4010b2008510041e8020e40106a0083101e2f80f178078b604c5a01e2b80f158078a6e7452035af81ad6c0d6ae06b5300da7806d380369a03a5f00d2d80e95c034a603a4f01d2700e9340747e03a3e00d1d8068e40346606a3200d18b4857d8e2b6bb157558a980e53c0b29a0394b014a480e51c0728a03943014a081a4fc0d27606937034998064bc072560392700c9180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c01036008170040981ad500369003b44711360129900749801a4801d220069000dac801b4801da23849b0094c803a4c00d2400e9100348001c5e00e2e80ed340d68a01a5a0252b00e9180348a03a3e00d1e813150016a801c5e00e2eb88d65c26a204b4d01da4812d140768201a5900d288069340349201a4500d20b44575702aa0594d014a4816514052820085d0042a80213401092008450042081b17dca8b606c5772229806d7dc66bc01b5b00dab806d4c036a401b4f00da6806d2c0369401b47035a3006d14034bee025e00d2d806968034ae04a5600d298069480349e03a4e00d268068fc0347c01a3d678afb1456d6e2aea9153498a781a52c0d28e6c14300c9f8064ec0326e0193300c978064b4032560292900c9381649403246019210042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b401056008290041380209401046008210040f80206c0102e00813 17 131071 7 127 11 2047 21 2097151
def cc_40_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b033602680cb838d151a02300c30686010a0604240017c08f801d833a027400e011c0037816e02dc01b40b5036902d201a00b2835b1423282440009 0x8e91a474d123c8a801a388e11a4a15900369125344709363cc97007499231288f8920020a2360491935c8c2b227cdb1b66b802b4c8a8a40165121c269165648a92600a9000b2890f13089ab200ad300b2790d13087922444572182790a1340040c418052122490501487a2a4384f210249040148622a4244d2126890a4540149c4204d20a269053448322a00a4e2082691056401524434910d22d8a715c02ca642c4f20e268008188180a01b17c0d8ba04c5b0262d01315c098ac06c559922a01ad7c0d6bc06b5d025a7812d380969aff25f0252d81295dea4a6ef24f0352581a91dc84872f23f01d1ecb08ec034732a23701d1ac688cc03462dd15f024ad81255d682a6a114f034a581a51cee2871713f02c9ec504ec052731213702c9ac084cc052625c12f268958f449c522460085f0042d80215c010a60084f0042580211c010860083f0041e8020ec01072008370041a8020cc010620082f0041580209c010460081f0040d80205c0102603c5c00e2c007150078a0fe358035aa0069200748804c647ea2c01b150076b801b5800daa00ed400347003a34 15 32767 7 127 11 2047 21 2097151
def cc_40_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe749dc95b849a42890287c28682854282956280211ad118011010e060e000d810b840b01090409000606050205000304030002810201020001810003 0x1b17e768bc06c5d025ad812d680d6b204b57025ab01ad4c0d6a204b47025a3012d16004be04a5b0252bbd894c0d49e03a4d035258069240d48e03a45035218069040d47e06a3b0351b81a8cdbc2be0495b024abad454c0d29e0594d034a580a5240d28e05945034a180a5040d27e0693b0349b81a4ccc625e5412b228938c448c010be0085b0042b80214c0109e0084d004258021240108e00845004218021040107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c0d8ba00c5a0262b013154098a804b5e035ae802d380169a03a3d00d1c80e8d4034620593d0149c8164d4052620083d0041c8020d40106204c5f0262f01b174098ae04c5502629813148096ae04b56025aa812d3e7669c04b4d0252f81296c094ae04a537812781a92c0d48ee52430251f80e8f40947601a390251b80e8d40946601a31024af81256c092ae04953510a781a52c0d28e781430249f8124f409276029390249b8164d40926602931308979484ac8624e2f1230042f80216c010ae008530042780212c0108e008430041f8020f401076008390041b8020d40106600831004178020ac0104e008230040f80206c0102e0081301da780ed2c0768e03b4301d2780e92c0748e03a430251f8128ec0146e04a3301ca780e52c0728e039430249f8124ec0926e049330349781a4ac0d24e069230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813025a7812d2c0168e04b4300d2780692c0348e01a4300d1f8068ec0346e01a33024a781252c0928e049430349f81a4ec0d26e0693300c978064ac0324e019230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813025a7812d2c0968e04b4302d2781692c0b48e05a430251f8128ec0146e04a3302ca781652c0b28e059430249f8124ec0926e049330349781a4ac0d24e069230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813025a7812d2c0168e04b430252781292c0948e04a430351f81a8ec0d46e06a33014a780a52c0528e029430149f80a4ec0526e029330149780a4ac0524e029230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e0081300da7802d2c0168e00b4300d2780292c0148e00a430251f8128ec0146e04a3300ca780652c0328e0194300c9f8064ec0326e0193300c978064ac0324e0192300c2780612c0308e018430141f80a0ec0506e028330141780a0ac0504e0282300c0f80606c0302e018130262f813178098ba04b5f025af01ad740969e04b4e025a5812d240968604b42035a0cc8d00094be04a5e01d2ece4970094b601a590252b80e954094a604a5200d28ce09400949e04a4b0252381290c0d47e06a3b0351b81a8cc092be0495e02caecdc570092b602959024ab812554092a604952014a8cd85400929e0494b024a381250c0d27e0693b0349b81a4ccbe25e5012b208938b448c010be0485e0042ecd4170010b6008590042b802154010a600852004288021400109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c0168c00b45025a7812d3a6669a04a4f0252701292c0948e04a43025214c08fe5c4772b2379411981253c0929c0494b024a381250c092851813f8b09dc4c4de202665e12f278958fc49c582460084f0242700212c0108e00843004210020fc0107600837004198020bc01056008270041180207c010360081700409cc4d7260ac8ed36c7e9ae006d325a49003a449311a4b95925a69801b4001d2249c8c256ac801b4c01d1e4948c24e6892925c92094488490010511e024908924740924e8a92623c90092470092488a921234909a24891500347120234 16 65535 7 127 11 2047 21 2097151
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_40_9 (Nat.sub p 288)) (cc_40_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_40_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_40_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_40_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_40_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_40_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_40_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_40_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0xb4f9db4e00b4b9aa5c9aa509a95c9a9509a85c00b4799b4d8145498b5c985648123f96d6496b4c8123b95d648123794a5c8dd64934549323c8db44924548d9289045490b44902348d9248e4548eb448e2348d824812338cb5c8c5648113f8ad648aa4c8113b89d64811378895c81d64874548713c81a44864548193c8445484b4484134819348245482b4482134818148113300b437e35f7e3537ec5e7ec527e34900a4f7d24e00a4b7c35100a477945f7945379c5e79c527924e00a4375c5b75c5376b5976b5175b5e75a5200a3f74a5e00a3b73c5200a377045b704537035e70b5970b517025e00a3367b5f67b536dc5e6dc5267b4967a5f67a536bb5467a3f6aa5467a3b69c5867a376826c6825467a330094f669446234f659346234b645606415c6234763134623436214e0094b5bb5160b6c5ba3f5f4605f26c5ba3b5e4605ba375c4605c26c5c25c5ba33009475245f524535235f52353589445234f579345234b565605615c52347551345234352c5e52c5252a4d52a455214e009434945b494534fb594fb514935e4eb544925f4da444925b4cb6c492574b25c4b244492534924f49243491520093f4815443b5f4713443b5b45c604596c43b574493443b534395e0093b3d452424583d25f40d6040a5c3d25b3fc603d2573dd603da5c3da4c3d253009373345b334533b1543335f3a1343335b38c603896c3335737934333533334f333433325e33b5933b5133a5d33a553315e00933322542bc5f312442bc5b3026c2bc572ed642ea442bc532db492ba5e2c35e2c3522ba4e0092f2a9542445f299442445b2896c24457275642714424453263492415e24b5e24b522414e0092b233581a45f223481a45b213601a457203501f5641f3481a4531d4591d4511d24e1a3521ac5e1ac521aa5e1aa521a34200927191540145f181440145b1716c014571556415c5415144014530fb4f0fb4b12a501295c0fb4711a401045410b44101340fb43012340db5d0db550db490115e0ac5a0ac560ab5e0b4540ab520114e01b4f01b4b0885001b47078400745401b430223f0223b049400484002237031300303002b44022330192401014009230001f 9 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 317 bds_40 (dagTraceF m_40 s_40 8 f_40) (cur_40 0) s_40 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 64 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_2 : treeBlockF 64 96 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_3 : treeBlockF 96 128 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_4 : treeBlockF 128 160 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_5 : treeBlockF 160 192 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_6 : treeBlockF 192 224 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_7 : treeBlockF 224 256 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_8 : treeBlockF 256 288 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_9 : treeBlockF 288 317 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nj_40_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_1 (fun _ h1 h2 => treeBlockF_at nb_40_2 h1 h2)
theorem nj_40_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_2 (fun _ h1 h2 => treeBlockF_at nb_40_3 h1 h2)
theorem nj_40_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_3 (fun _ h1 h2 => treeBlockF_at nb_40_4 h1 h2)
theorem nj_40_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_4 (fun _ h1 h2 => treeBlockF_at nb_40_5 h1 h2)
theorem nj_40_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_5 (fun _ h1 h2 => treeBlockF_at nb_40_6 h1 h2)
theorem nj_40_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_6 (fun _ h1 h2 => treeBlockF_at nb_40_7 h1 h2)
theorem nj_40_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_7 (fun _ h1 h2 => treeBlockF_at nb_40_8 h1 h2)
theorem nj_40_9 : ∀ i, 0 ≤ i → i < 317 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_8 (fun _ h1 h2 => treeBlockF_at nb_40_9 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 317 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 317 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := nj_40_9
theorem lb_40 : LowerBin m_40 s_40 g_40 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xffff00000000ffff
def s_41 : List Nat := [0x5555000000005555, 0x3333000000003333, 0xf0f000000000f0f, 0xff0000000000ff, 0xffff]
def g_41 : Nat := 0x117000000001777
def ep_41 : Nat := 0x16000000000060010600000000060001120000000012220114000000001444
theorem epk_41 : ep_41 = edgePack 0xffff00000000ffff g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_33, s_33, 7, g_33), (m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_11, s_11, 4, g_11), (m_8, s_8, 4, g_8), (m_17, s_17, 4, g_17), (m_9, s_9, 4, g_9)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_33
  · exact lb_10
  · exact lb_12
  · exact lb_11
  · exact lb_8
  · exact lb_17
  · exact lb_9
theorem sub_41 : ∀ b ∈ bds_41, 0xffff00000000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x892c8881870386817a987a0178837801780077816b986b016a816982658865016402630263006300628162015f855f805f805e825e0152183bad14ce00a80001 0x5069e2734b121a387cd0c0749e03a4b01d2380e90c0747e03a3b01d1b80e8cc0329e0194b00ca380650c0327e0193b00c9b8064cc0325e0392e00c9680213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103a0081b0040d00205c0302c008150180a00204c038a81634000d2800a540036b801c5e00e2e874d74386aa06b4d0d9a481ad142a68201a5900d288069340349201a4500d2080a564052a20294d014a480a514052820084d004248021140108201b440b1a0006940052a001b480b22a065168308ac1735e025ad012d582a6a401b4e00da68069240348201a3d00d1c8068d40346202949014a080a4f40527202935014988020f4010720083500418830490162480f34004892038d00074b801a5002cae00a540102480185c088280184900a2480f0400722a0104900e460062300291800e530142800184c0482001c4c00c060053440611f82c8ec1046e0423301c9f80e4ec0726e0393301c9780e4ac0724e0392300c1f8060ec0306e0183300c178060ac0304e0182300c0f80206c0102e00813099a7848d2c2068e0d34300d2780692c0348e01a4300d1f8068ec0346e01a33014a780a52c0528e029430149f80a4ec0526e0293300c978064b4032560192a00c938064980524a031240049180613c030960184700c218060fc030760183700c198060bc01056008270041180607c0103600817004098c517c5e8b62d45714a29806d7c036b601b5700da9806d3c0369601b4700da180a97c054b602a570152980a93c0549602a47015218068fc0347a01a3b00d1d0068dc0346c02a350f11a00657c342bc0195b00cad00655c092ac0195300ca900653c2829c0194b00ca500651c0d28c0194300ca10064fc0327c0193d00c9780a4b80325a0085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c01034008190040c00205c0302c008150100a00204c010233c34f9d1a5cd0d1e02686fb24f7c925bdc91de2486ea23f7411db988ddbe466ce14f618a5ad851d462869113f4309d9e44dcca2665612f238958cc49c022460084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040d80205c010260001f 16 65535 7 127 11 2047 21 2097151
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb01ba3b7406c84d9017e6afc05d84bb016e1274d27ce4f008c251801e89380a4c4884290011e042c205408a0112042204244040105060a001008004 0xfd59025b43b3600d6b0dcd401da63e34807688d4d000d2403a440529016510f89003b440d4a80e9102ca23c459768a20ed741daa83a5e074bae8938352506a466a484068f8151d02a3603464165742caa8192d0525206494149080859010a2020b4041480825010420ed10252a03a440b2880a8d00c920082803048e1179ba2903b4d0768ad8978252d04a566a4a40e9381d2681a3e054740a8d80d190594d0b28a064b4149481925052420212404208082d01052020940410c545f868b70515dea2983b5f076bc0ed6c25ad03b57076ac0ed4dc9a903b4f0769c0ed2c35a503b470768c0ed0da1a103a5f034b60e95c0d2983a4f034960e91c0d2182a3f0547c0a8f42caf8295b0b2ae0a54c2ca78294b0b28e0a50c0c9f8193e0327a064bc0c970292b052520648c0c91029213c2400217c042d80857010a60213c04258084701086020fc041e8083b01072020dc041a8083301062020bc04168082b0104e0209404118081f0103a0206c040b8081501026a08d0e8b6049640d2b80656190aa01950010304c051391a1915c0d2a8125300ca4301440328002060900a03a5c092b8944900c2e00850588a00edb00db005a6c054c0908d170b601968092c806580e0ae04954302981a5100c36008600103040051111a1614c5628802060700a21124568a88049162b21f2342a2980652150a2019400103034050600a0b01446680280500c2622340074b89894128ae01950030b802140400a0701446480844d0280a21344448a8064e1009a04014 15 32767 7 127 11 2047 19 524287
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a809a80970797008c168c008b8180965b4b5b005904590057045602508b508050804d074d004216420041813696114b11000d870d800a070804020c01810003 0x5e564036900ed12c12601a48ba488069000e2f01c5d0d69b6cd2435a2d8341034b2069440d2681a490348a069042cae859550729a0a5241ca2829410109a021240422808410347164d7825ad04b56b06a406d380da681a4903482068f40d1c81a3503462165342ca28393d052720e4d414988083d01072020d40418e345fc28b77d15ee22981b5f036b606d5c0da981b4f0369606d1c0da181a5fb44bc0696c0d2d01a57094ac0694c0d2901a4fae49c0692c0d2501a470d48c0690c0d2101a3f0347c068f42caf8295b0b2ae0a54c2ca78294b0b28e0a50c0c9d8193a05272064dc0c9b01933032620649c0c9303925010be0216c042b808530109e0212c0423808430107e020f4041d808370106a020cc04178082d01056020a40413808250104602084040f8081b0102e0204c34ae02958aa2a80a54024a602948a62880a5000d280495c9e8a00edb00db005a6c054c1445b014b404964052c0061b004304f564054901691248a6029489c2880a500162f02c5d0d69b30d2435a2c9341074ba0e9541d2681a490748a0690414ac829510529a0652414a2819410109a021240422808410327128d7825ad04b56926a40ad3815a683a4d0748a0e8f40d1c83a35034620a52414a08293d032720a4d40c988083d01072020d40418d445fa48b74115e6a2983b5f036b60ed5c0da983b4f036960ed1c0da182a5f054b60a95c152982a4f054960a91c152181a3f0347c0a8f4151b82a3503466068c814afcb15e052b60a56814ab84956052a60a54814a7c814e052960a52814a386946052860a508149b839360526a064bc0c970192d010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b40415808270104a0208c040f8081d0103602064040b8081501026020441dae46358076a81ad4035a4383405024012da1e1b003b4c886900ed1025a027120808a0068c13098029207e8a00edb025b403b64846c00e9b00d300596c052c0904800c36008604626012d6201a822120 16 65535 7 127 11 2047 19 524287
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x91049002900090008a0c65c961095c895c80598659805588548254804e8c4e804c844888438a3e8a3e803d823d013d00301a0acb0a800884088006840582000b 0x5c6c03c6803c647f46006a5403a4404d687d56003b5c01b507c25c01a5805a5401a507b24c06a44029280592405c5f05c5e05c5b04c5a05c5704c5605c538545206b5f06b5b06b5706b5302b4f02b4e02b4d8325f8025b7e2577a25305a4f03a4d05a4b01a4905a4703a4505a4301a4106a3f06a3b06a3706a330595f0295b05957029530594f0594e0594d0593f0593e0293b029390293306932029310592f0292b05927029230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081306a5402a4805a446a16c049640494c02948059440294006d6402a4805a446916c049640594c0294804944029406816c049640395c02958761540295002a3805a340194c039440193c029387413401930049540394406c6c7246005a6c02a607116c0296803964029606715c049540193c039340193c029386f1340193002a4805a440394c0194801944029400193c0393406c5406a5402a3805a340194c039440193c02938039340193002c5e02c5d05b4d06b450295a0495605946029450593e0293d04c5400b5401c5402c5e02c5d6a3596935104b4d05b4904b4505b416825d6725503a4d01a4903a4501a4102959029510294d0294902945029410085d008550084d00849008450084106c5f7845b06c57774537535f7335b703576e3536d34f06b4b06b476c34302a5f6b25e02a5b02a5702a5302a5202a4f02a4d02a4b02a4a02a4706a4602a4502a3f02a3b02a3702a330295f6615e0295b0295a029570495602953029520294f0594e0294d0293f0193e0293b0293a029370393602933019320292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081106a5c01a586425401a5004a4c01a486224401a4003a5c029505e45003b6c01b606026c01a6804a6401a600596c029600186c00860 16 65535 7 127 11 2047 20 1048575
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e968e808c848c808986898086868601860083067f087b08760a50cb50804d864d804b844b804b8048864880448838981449061c060003060300030000060000 0x5c5e05c5da03599f35104b4d02b4904b4502b4103a4d01a4903a4501a410595d059550594d0294905945029410084d00849008450084103b5c05b589d35403b5005a4c01a489b24401a4002928059249936c03b6803b6405b600596c0296001b449725c06a5405a4c01a489624401a4001b4c02b4801b4403b4001a4803a44029380593401b4803b4403a4c01a4802a4401a40029280592404b5a04b5602b4e02b4d0595e0295d0294a06946059360293506c5fa245b06c57a145305b5f9e35e05b5b04b5a05b5704b5605b5305b5202b4f02b4e02b4d9c25f9a25b98257952539424f06a4b06a479324305a3f03a3d05a3b01a3905a3703a3505a3301a310595f0595e0295b0595702953921520294b0694a02949059470594602943029410593705936059350592f0292b05927029230085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b00817008130395c0295890154029500193c039340193c029388e1340193006c6c8c4608b16c02968039640296002a3805a340194c039440193c02938891340193002c5e02c5d06b5d06b5505b4d04b4905b4504b4103a4d01a4903a4501a4102959029510294d0294902945029410693e029320084d00849008450084106c5f06c5b06c5706c538f35f8d35b8a3578835306b4f06b4b06b4706b4302a5f02a5b02a5702a5302a4f06a4e02a4d02a4702a4502a4302a4202a3f02a3b02a3702a330295f8715e0295b0295a029570495602953029520294705946029450293f0193e0293b0293a029370393602933019320292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081106c5d06c5505b5e05b5d04b4e02b4a02b4604b42822597d25103a3d01a3903a3501a310595d059550594e069420593d02939059350293100859008510083d00839008350083103c5c8445805c5403c5003a4c01a4004d68825608125c01a5805a5401a50 16 65535 7 127 11 2047 20 1048575
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x90808d868d808b848a828a808a80848c60495b89570953084e0a4e004b064b00470846024600400c40003e043e003d023c813c802f9a0a4b0608018901800003 0x6c6cbf460be26c01a6804a6401a6003c6c04c6803c64bc46004a5403a4406c6cba46003b6c01b60b926c01a6804a6401a60b825c04a54029280592402c5f02c5e02c5d04b5f06b5d04b5b04b5904b5704b5504b53c235104b4f04b4b04b4704b4304a5f03a5d04a5b01a5904a5703a5504a5301a5104a4f04a4b04a4704a43c023fbd23bbb237b72330495f0495e0595d0494f0494e0294b029490294304942029410593f0293b05937029330592f0292b05927029230085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081304a6402a5805a540595c029580595402950a814c0694404d6402a4805a44a715c069540594c02948059440294002a5805a540395c0195801954029500193c0393404c6404a6402a3805a340194c039440193c029380393401930a615c069540394c02948b11440294002a3805a340194c039440193c02938af13401930069540394404d68ad56005a5c02a50ac15c029580395402950a514c069440193c039340193c02938aa1340193004c5400b4401b44a845ea745205b5e04b5a04b5605b5202b4e02b4da624da524503a3d01a3903a3501a3102949029410293d0293902935029310084d008450083d008390083500831b545f04c5b04c57b4453b335f04b5b04b57b2353b034fae34bab347a934302a5f02a5d02a5b02a5a02a5704a5602a5502a4f9224e02a4b02a4702a4302a4202a3f02a3b02a3702a330295f0595e0295d0294fa414e0294b0294a029470694602943029420293f0193e0293b0293a029370393602933019320292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b0081900817008150081300811a046c04c6405b4c02b4802b4404b40029380593406d649f46c04c6404b4c02b4802b4405b40029380593404c5400b5405934 16 65535 7 127 11 2047 20 1048575
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9788930993009183869682887e887e807c847c807986798076867601760073064dcb4d804a864a8048844880488045864580418835981149031c030000060000 0x5c5c02c5802c5405c50dc35806b54029480594404c64db45806c5405b5c02b5802b5405b50029380593404c5400b4405934dc45edb45202b5e04b5a04b5602b5205b4e05b4d03a3d01a3903a3501a310594d059450493d0293904935029310083d00839008350083101c5c02c5801c5403c5001a5803a54029480594401b5803b5403a5c01a5802a5401a50029280592405b5c03b58d735403b5005a5c01a58d525401a50029280592403c5cd345803c5405c500594c0294001c54d126c04a6405a5c01a58d025401a5002c5f02c5e02c5dde35f04b5b04b57dd35305b4f05b4d05b4bda34905b4706b4505b4305b41d925f04a5b04a57d825305a4f03a4d05a4b01a4905a4703a4505a4301a41d623fd423bd2237cf2330295b0495a02959049570495602953029510494704946049450593f0593e0293b05937029336b1320592f0292b05927029230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b00817008130394c02948cd144029400193c039340193c02938cb1340193004d68c9560c815c02958039540295002a3805a340194c039440193c02938c61340193004c5a04c5604b5e04b5a04b5604b5202b4e02b4d03a3d01a3903a3501a310495e0295202949029410293d0293902935029310083d00839008350083104c5f04c5b04c5704c5304b5f04b5b04b5704b53cc34fca34bc7347c534302a5f04a5e02a5d02a5702a5502a5302a5202a4f02a4b02a4702a4302a3f02a3b02a3702a330295704956029550294fc414e0294b0294a029470694602943029420293f0193e0293b0293a029370393602933019320292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081104c5a04c5604b5e02b5a02b5604b5204b4e04b4dbf249ba24103a3d01a3903a3501a310495e049520594d059450593d02939059350293100849008410083d008390083500831c136c03b6804b6403b6003a6c01a60 16 65535 7 127 11 2047 20 1048575
def cc_41_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdac06d00f522d83cbbbcc54d268a3920c98e04c5e262f01168284cd3912dc010db896dc03680d9e2cca0a5265a6260e892661c20e48f4247112338a19c00ca084b34004b 0x131500168803a347f22f3f5148036bc04b5a025ab006d480769c03b4d01d2680e9140747a01a3901d1a8068c40b27a0293902c9a80a4c40107a008390041a8020c4038be01c5e00e2ec00d7c096b604b577f9a980ed3c0769a03b4b7e1a480ed1c0d68a03b4301da080696c094b401a5901d2b80e958034a601a5101d2380e9180748a03a3f01d1f0068ec0746e01a337191936457c092b604957598a980e53c0729a0394b014a480e51c0b28a03943014a0a704fd1e276831373a8998064bc072560392700c9180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c010360081700409813168098ac04b5e01dad00ed58096a401b4e00da6812978034a401a4900d208068f40347201a3500d188164f40527205935014988020f401072008350041881317c098b604c5702629806d7c096bc01b5d00dab806d54036a601b5200da7806d2c0368e01b4300d2b80e958034aa01a4f7d12700692c0349401a470352300690c0348401a3f00d1f0068f4092be0495b024ab81254d3429e8d14b400a39cc50c0327e0193b00c9b8064cc0325e0192d00c9580a4a40324e0592500c91806484010be0085b0042b80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082d004158020a40104e00825004118020840103e0081b0040b80204c098b404c56025af006d68036ac04b5201da700ed34074bc04a5201d2680e9140747a01a3901d1a8068c5182927214102c9e80a4e40b26a02931004248021040107a008390041a8020c4038be01c5e00e2e80ed7c0d6ba03b5b01dac80ed5c076aa03b537c1a8812d3c0969604b47025a180e97c074bc03a5d01d2780e9380349601a4900d218129080348203a3f00d1d80e8dc034660395f02cae80e56c052b20395701caa80e54c052a20494f024a581251c092869813f4509d9f84dce02660192f01c9580e49c032460085f0042e80216c010b2008570042a80214c010a20084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102604b6400dac00ed50074b801a5801d2a006941e849806a44026b2006d2007688f325c0352a00e9300349003a4400d2001315001688f445e79a2900ed78096b404b5601da9006d380369a01a4900d208068f40347201a3500d18a5c534f628a0593d0149c8164d4052620084d004228020f4010720083500418bd917c098b604c577aa29806d7c036ba01b5b00dad006d5c096ac01b5500da7bacd380369601b4700da1806d08034be03a5e00d2e80693de449c01a4b00d2500691c0d48c01a4300d210068fc0347c01a3d6c0af81256c092aeb21534a8a7a2052cf428e6e14300c9f8064ec0326e0193300c978064b4032560292900c9381649403246019210042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b401056008290041380209401046008210040f80206c0102e00813772360131900769801b4800da200ed000347003a34036b23b51b0098c803b4c00da4006d100768001a3801d1a013150016a803a3401e2f00f175dc6b2ed351025a6806d240968a01b4101d2e80e9540749a01a4901d228069040b29a0294902ca280a5040109a0084900422802104076b404b5600da7006d34074bc01a5d00d2501a9180746c01a350362fbc116c0d8aeef45301dafbb0d78076b603b5a01dab812d58076a603b5200da7806d380369a03a5f01d2f00696c074ae01a537592900692c0d49401a4901d2380e9180348601a4101d1b80e8d80746ad615f660adb0055d602a69414f034a581a51cda2860393f01c9e80e4ec052720393702c9a80e4cc052620192f01c9580e49c032460085f0042d80215c010a60084f0042580211c010860083f0041e8020ec01072008370041a8020cc010620082f0041580209c010460081f0040d80205c0102601c5e00e2e81ad740d6aa03b4d025a480ed140968201a5900d288069340349201a4500d2081a8f8034640594d014a4816514052820084d004248021140108206c5f0362d81b15c0d8a601b5f00dad806d5c036a601b4f035a7006d340368e01b4500da1806d08034bee925e00d2d806968034ae04a5600d298069480348e03a4600d228068fc0347c01a3d6a0afb2856d7a2aeae153034a781a52c0d28e0694300c9f8064ec0326e0193300c978064b4032560292900c9381649403246019210042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b401056008290041380209401046008210040f80206c0102e008130362e81b154076bc03b5d025a7006d280368c04b4201d2e80e9540749c06a4201d1e8068e40746a01a31648acab45440b27a0293902c9a80a4c4010b2008510041e8020e40106a0083101e2f80f178078b604c5a01e2b80f158078a6e7452035af81ad6c0d6ae06b5300da7806d380369a03a5f00d2d80e95c034a603a4f01d2700e9340747e03a3e00d1d8068e40346606a3200d18b4857d8e2b6bb157558a980e53c0b29a0394b014a480e51c0728a03943014a081a4fc0d27606937034998064bc072560392700c9180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c01036008170040981ad500369003b44711360129900749801a4801d220069000dac801b4801da23849b0094c803a4c00d2400e9100348001c5e00e2e80ed340d68a01a5a0252b00e9180348a03a3e00d1e813150016a801c5e00e2eb88d65c26a204b4d01da4812d140768201a5900d288069340349201a4500d20b44575702aa0594d014a4816514052820085d0042a80213401092008450042081b17dca8b606c5772229806d7dc66bc01b5b00dab806d4c036a401b4f00da6806d2c0369401b47035a3006d14034bee025e00d2d806968034ae04a5600d298069480349e03a4e00d268068fc0347c01a3d678afb1456d6e2aea9153498a781a52c0d28e6c14300c9f8064ec0326e0193300c978064b4032560292900c9381649403246019210042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b401056008290041380209401046008210040f80206c0102e00813 17 131071 7 127 11 2047 21 2097151
def cc_41_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b033602680cb838d151a02300c30686010a0604240017c08f801d833a027400e011c0037816e02dc01b40b5036902d201a00b2835b1423282440009 0x8e91a474d123c8a801a388e11a4a15900369125344709363cc97007499231288f8920020a2360491935c8c2b227cdb1b66b802b4c8a8a40165121c269165648a92600a9000b2890f13089ab200ad300b2790d13087922444572182790a1340040c418052122490501487a2a4384f210249040148622a4244d2126890a4540149c4204d20a269053448322a00a4e2082691056401524434910d22d8a715c02ca642c4f20e268008188180a01b17c0d8ba04c5b0262d01315c098ac06c559922a01ad7c0d6bc06b5d025a7812d380969aff25f0252d81295dea4a6ef24f0352581a91dc84872f23f01d1ecb08ec034732a23701d1ac688cc03462dd15f024ad81255d682a6a114f034a581a51cee2871713f02c9ec504ec052731213702c9ac084cc052625c12f268958f449c522460085f0042d80215c010a60084f0042580211c010860083f0041e8020ec01072008370041a8020cc010620082f0041580209c010460081f0040d80205c0102603c5c00e2c007150078a0fe358035aa0069200748804c647ea2c01b150076b801b5800daa00ed400347003a34 15 32767 7 127 11 2047 21 2097151
def cc_41_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe749dc95b849a42890287c28682854282956280211ad118011010e060e000d810b840b01090409000606050205000304030002810201020001810003 0x1b17e768bc06c5d025ad812d680d6b204b57025ab01ad4c0d6a204b47025a3012d16004be04a5b0252bbd894c0d49e03a4d035258069240d48e03a45035218069040d47e06a3b0351b81a8cdbc2be0495b024abad454c0d29e0594d034a580a5240d28e05945034a180a5040d27e0693b0349b81a4ccc625e5412b228938c448c010be0085b0042b80214c0109e0084d004258021240108e00845004218021040107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c0d8ba00c5a0262b013154098a804b5e035ae802d380169a03a3d00d1c80e8d4034620593d0149c8164d4052620083d0041c8020d40106204c5f0262f01b174098ae04c5502629813148096ae04b56025aa812d3e7669c04b4d0252f81296c094ae04a537812781a92c0d48ee52430251f80e8f40947601a390251b80e8d40946601a31024af81256c092ae04953510a781a52c0d28e781430249f8124f409276029390249b8164d40926602931308979484ac8624e2f1230042f80216c010ae008530042780212c0108e008430041f8020f401076008390041b8020d40106600831004178020ac0104e008230040f80206c0102e0081301da780ed2c0768e03b4301d2780e92c0748e03a430251f8128ec0146e04a3301ca780e52c0728e039430249f8124ec0926e049330349781a4ac0d24e069230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813025a7812d2c0168e04b4300d2780692c0348e01a4300d1f8068ec0346e01a33024a781252c0928e049430349f81a4ec0d26e0693300c978064ac0324e019230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813025a7812d2c0968e04b4302d2781692c0b48e05a430251f8128ec0146e04a3302ca781652c0b28e059430249f8124ec0926e049330349781a4ac0d24e069230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813025a7812d2c0168e04b430252781292c0948e04a430351f81a8ec0d46e06a33014a780a52c0528e029430149f80a4ec0526e029330149780a4ac0524e029230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e0081300da7802d2c0168e00b4300d2780292c0148e00a430251f8128ec0146e04a3300ca780652c0328e0194300c9f8064ec0326e0193300c978064ac0324e0192300c2780612c0308e018430141f80a0ec0506e028330141780a0ac0504e0282300c0f80606c0302e018130262f813178098ba04b5f025af01ad740969e04b4e025a5812d240968604b42035a0cc8d00094be04a5e01d2ece4970094b601a590252b80e954094a604a5200d28ce09400949e04a4b0252381290c0d47e06a3b0351b81a8cc092be0495e02caecdc570092b602959024ab812554092a604952014a8cd85400929e0494b024a381250c0d27e0693b0349b81a4ccbe25e5012b208938b448c010be0485e0042ecd4170010b6008590042b802154010a600852004288021400109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c0168c00b45025a7812d3a6669a04a4f0252701292c0948e04a43025214c08fe5c4772b2379411981253c0929c0494b024a381250c092851813f8b09dc4c4de202665e12f278958fc49c582460084f0242700212c0108e00843004210020fc0107600837004198020bc01056008270041180207c010360081700409cc4d7260ac8ed36c7e9ae006d325a49003a449311a4b95925a69801b4001d2249c8c256ac801b4c01d1e4948c24e6892925c92094488490010511e024908924740924e8a92623c90092470092488a921234909a24891500347120234 16 65535 7 127 11 2047 21 2097151
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_9 (Nat.sub p 288)) (cc_41_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_41_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_41_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0xb4f9db4e00b4b9aa5c9aa509a95c9a9509a85c00b4799b4d8145498b5c985648123f96d6496b4c8123b95d648123794a5c8dd64934549323c8db44924548d9289045490b44902348d9248e4548eb448e2348d824812338cb5c8c5648113f8ad648aa4c8113b89d64811378895c81d64874548713c81a44864548193c8445484b4484134819348245482b4482134818148113300b437e35f7e3537ec5e7ec527e34900a4f7d24e00a4b7c35100a477945f7945379c5e79c527924e00a4375c5b75c5376b5976b5175b5e75a5200a3f74a5e00a3b73c5200a377045b704537035e70b5970b517025e00a3367b5f67b536dc5e6dc5267b4967a5f67a536bb5467a3f6aa5467a3b69c5867a376826c6825467a330094f669446234f659346234b645606415c6234763134623436214e0094b5bb5160b6c5ba3f5f4605f26c5ba3b5e4605ba375c4605c26c5c25c5ba33009475245f524535235f52353589445234f579345234b565605615c52347551345234352c5e52c5252a4d52a455214e009434945b494534fb594fb514935e4eb544925f4da444925b4cb6c492574b25c4b244492534924f49243491520093f4815443b5f4713443b5b45c604596c43b574493443b534395e0093b3d452424583d25f40d6040a5c3d25b3fc603d2573dd603da5c3da4c3d253009373345b334533b1543335f3a1343335b38c603896c3335737934333533334f333433325e33b5933b5133a5d33a553315e00933322542bc5f312442bc5b3026c2bc572ed642ea442bc532db492ba5e2c35e2c3522ba4e0092f2a9542445f299442445b2896c24457275642714424453263492415e24b5e24b522414e0092b233581a45f223481a45b213601a457203501f5641f3481a4531d4591d4511d24e1a3521ac5e1ac521aa5e1aa521a34200927191540145f181440145b1716c014571556415c5415144014530fb4f0fb4b12a501295c0fb4711a401045410b44101340fb43012340db5d0db550db490115e0ac5a0ac560ab5e0b4540ab520114e01b4f01b4b0885001b47078400745401b430223f0223b049400484002237031300303002b44022330192401014009230001f 9 11
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 317 bds_41 (dagTraceF m_41 s_41 8 f_41) (cur_41 0) s_41 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_6 : treeBlockF 192 224 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_7 : treeBlockF 224 256 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_8 : treeBlockF 256 288 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_9 : treeBlockF 288 317 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nj_41_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_5 (fun _ h1 h2 => treeBlockF_at nb_41_6 h1 h2)
theorem nj_41_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_6 (fun _ h1 h2 => treeBlockF_at nb_41_7 h1 h2)
theorem nj_41_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_7 (fun _ h1 h2 => treeBlockF_at nb_41_8 h1 h2)
theorem nj_41_9 : ∀ i, 0 ≤ i → i < 317 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := block_join nj_41_8 (fun _ h1 h2 => treeBlockF_at nb_41_9 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 317 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 317 (dagTraceF m_41 s_41 8 f_41) cur_41) i = true := nj_41_9
theorem lb_41 : LowerBin m_41 s_41 g_41 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def g_42 : Nat := 0x117171717171777
def ep_42 : Nat := 0x1600006000001600000000600016000000000060010606060606060001121212121212220114141414141444
theorem epk_42 : ep_42 = edgePack fullMask g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_34, s_34, 9, g_34), (m_35, s_35, 9, g_35), (m_36, s_36, 9, g_36), (m_39, s_39, 9, g_39), (m_40, s_40, 9, g_40), (m_41, s_41, 9, g_41), (m_37, s_37, 8, g_37), (m_38, s_38, 8, g_38), (m_28, s_28, 7, g_28), (m_32, s_32, 7, g_32), (m_33, s_33, 7, g_33)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_34
  · exact lb_35
  · exact lb_36
  · exact lb_39
  · exact lb_40
  · exact lb_41
  · exact lb_37
  · exact lb_38
  · exact lb_28
  · exact lb_32
  · exact lb_33
theorem sub_42 : ∀ b ∈ bds_42, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x3e01 0xc5f0c5b0c570c530b5f0b5b0b570b531b4f1b4b1b471b430a5f0a5b0a570a531a4f1a4b1a471a432a3f2a3b2a372a33095f095b09570953194f194b19471943293f293b29372933392f392b89276923085f085b08570853184f184b18471843283f283b28372833482f482b98276823581f581ba8177813003f 7 127 6 63 11 2047 16 65535
def f_42 : Nat → Nat × Nat := unpackForestF 0x3f 1 6
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 fullMask g_42 ep_42 1 bds_42 (dagTraceF fullMask rootStock 10 f_42) (cur_42 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42 : treeBlockF 0 1 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 1 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 1 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := fun _ h1 h2 => treeBlockF_at nb_42 h1 h2
theorem lb_42 : LowerBin fullMask rootStock g_42 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def wg : List Gate := [⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.and, [14, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4276676840 * 2 ^ 32 + 3907577992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4276676840 * 2 ^ 32 + 3907577992)) (12 - 1) := by
  rw [show canon fullMask (4276676840 * 2 ^ 32 + 3907577992) = g_42 by decide]
  exact lb_42

end PEqualNP.Outside.L_meta_93003

theorem PEqualNP.Outside.L_meta_93003 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676840 * 2 ^ 32 + 3907577992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676840 * 2 ^ 32 + 3907577992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_93003.table2_from_lowerBin (4276676840 * 2 ^ 32 + 3907577992) 12 PEqualNP.Outside.L_meta_93003.root_lb PEqualNP.Outside.L_meta_93003.wg 17 rfl PEqualNP.Outside.L_meta_93003.wfits PEqualNP.Outside.L_meta_93003.weval
