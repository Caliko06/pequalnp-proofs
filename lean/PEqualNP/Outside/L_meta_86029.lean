import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86029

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

def m_2 : Nat := 0x888800008888
def s_2 : List Nat := [0x80800000808, 0x8800000088, 0x8888]
def g_2 : Nat := 0x800000888
def ep_2 : Nat := 0x88000000000000000000000000800000080000000080000080000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x888800008888 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x888800008888 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xa0a00000a0a0000
def s_3 : List Nat := [0x202000002020000, 0xa0000000a0000, 0xa0a0000]
def g_3 : Nat := 0x20000020a0000
def ep_3 : Nat := 0x208000000000000000000000002000000080000000000000000000000020000020000000000000000000000
theorem epk_3 : ep_3 = edgePack 0xa0a00000a0a0000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xa0a00000a0a0000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xcc000000cc0000
def s_4 : List Nat := [0x44000000440000, 0xc0000000c0000, 0xcc0000]
def g_4 : Nat := 0x40000004c0000
def ep_4 : Nat := 0x48000000000000000000000000000000000000000400000008000000000000000000000004000000400000
theorem epk_4 : ep_4 = edgePack 0xcc000000cc0000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcc000000cc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x88888888
def s_5 : List Nat := [0x8080808, 0x880088, 0x8888]
def g_5 : Nat := 0x80888
def ep_5 : Nat := 0x8800000000000080080000000000008080000000000000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0x88888888 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x88888888 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_7 : Nat := 0xaa00aa00000000
def s_7 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_7 : Nat := 0x2002a00000000
def ep_7 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0xaa00aa00000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0f000000000000
def s_8 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_8 : Nat := 0x107000000000000
def ep_8 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_8 : ep_8 = edgePack 0xf0f000000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xff000000000000
def s_9 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_9 : Nat := 0x17000000000000
def ep_9 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_9 : ep_9 = edgePack 0xff000000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0x8888888888888888
def s_10 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_10 : Nat := 0x800080888
def ep_10 : Nat := 0x8088000000008000008800000000800080080000000080008080000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x8888888888888888 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_5
theorem sub_10 : ∀ b ∈ bds_10, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_10_1 (Nat.sub p 32)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 43 bds_10 (dagTraceF m_10 s_10 6 f_10) (cur_10 0) s_10 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 43 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) i = true := nj_10_1
theorem lb_10 : LowerBin m_10 s_10 g_10 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xa0a0a0a0a0a0a0a
def s_11 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_11 : Nat := 0x2000a020a0a0a
def ep_11 : Nat := 0x2080a0000000008000008000002000a00080000000000000000000000020000020000000000000000000000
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
def g_12 : Nat := 0x4040c000c0c0c
def ep_12 : Nat := 0x808000000040800000c0000040008000c0000000000000000000000000000000000000004040000000000
theorem epk_12 : ep_12 = edgePack 0xc0c0c0c0c0c0c0c g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xaa00aa00aa00aa
def s_13 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_13 : Nat := 0x2002a000a00aa
def ep_13 : Nat := 0x8008000000028000000a0000000000000000000020008000a000000020020000000000000000000000000
theorem epk_13 : ep_13 = edgePack 0xaa00aa00aa00aa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcc00cc00cc00cc
def s_14 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_14 : Nat := 0x4000c004c00cc
def ep_14 : Nat := 0x4800c0000000080000008000000000000000000004000c0008000000000000000000000004000000400000
theorem epk_14 : ep_14 = edgePack 0xcc00cc00cc00cc g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaaaa0000aaaa
def s_15 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_15 : Nat := 0x2a00000aaa
def ep_15 : Nat := 0xa8000000000000000000000002a000000a00000000800000a0000000020000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaa0000aaaa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaa0000aaaa0000
def s_16 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_16 : Nat := 0x20000020a0000
def ep_16 : Nat := 0x20800000000000000000000000200000008000000020000020a000000020000020000000000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaa0000aaaa0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcccc0000cccc
def s_17 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_17 : Nat := 0x40c00000ccc
def ep_17 : Nat := 0x8c0000000000000000000000008000000c00000040c00000c0000000000000000000000040000000000
theorem epk_17 : ep_17 = edgePack 0xcccc0000cccc g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccc0000cccc0000
def s_18 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_18 : Nat := 0x40000004c0000
def ep_18 : Nat := 0x480000000000000000000000040000004c0000000400000008000000000000000000000004000000400000
theorem epk_18 : ep_18 = edgePack 0xcccc0000cccc0000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_18 : ∀ b ∈ bds_18, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f00000f0f0000
def s_19 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_19 : Nat := 0x1070000030f0000
def ep_19 : Nat := 0x2080000000000000000000000060000000c0000000000000000000001020000030000000104000000000000
theorem epk_19 : ep_19 = edgePack 0xf0f00000f0f0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff000000ff0000
def s_20 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_20 : Nat := 0x170000005f0000
def ep_20 : Nat := 0x4800000000000000000000000000000000000000060000000a000000120000000000000014000000500000
theorem epk_20 : ep_20 = edgePack 0xff000000ff0000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_20 : ∀ b ∈ bds_20, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xaaaaaaaa
def s_21 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_21 : Nat := 0x20a0aaa
def ep_21 : Nat := 0x8a000000000000800a000000000020a0a0000000000020000000000000000000000
theorem epk_21 : ep_21 = edgePack 0xaaaaaaaa g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xaaaaaaaa00000000
def s_22 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_22 : Nat := 0x2002a00000000
def ep_22 : Nat := 0x28000000000002002a00000000000200080000000000020020000000000000000000000000
theorem epk_22 : ep_22 = edgePack 0xaaaaaaaa00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_22 : ∀ b ∈ bds_22, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccc
def s_23 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_23 : Nat := 0x4c0ccc
def ep_23 : Nat := 0xc8000000000004c00c00000000000080c0000000000000000000000000000400000
theorem epk_23 : ep_23 = edgePack 0xcccccccc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccc00000000
def s_24 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_24 : Nat := 0x4040c00000000
def ep_24 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_24 : ep_24 = edgePack 0xcccccccc00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f00000000
def s_25 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_25 : Nat := 0x107050f00000000
def ep_25 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f00000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_25 : ∀ b ∈ bds_25, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00000000
def s_26 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_26 : Nat := 0x17003f00000000
def ep_26 : Nat := 0x280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_26 : ep_26 = edgePack 0xff00ff00000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff000000000000
def s_27 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_27 : Nat := 0x1117000000000000
def ep_27 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_27 : ep_27 = edgePack 0xffff000000000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_27 : ∀ b ∈ bds_27, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaaaaaaaaaa
def s_28 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_28 : Nat := 0x2002a020a0aaa
def ep_28 : Nat := 0x2080a8000000028000008a00002002a000800a000020008020a0a0000020020020000000000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaaaaaaaaaa g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 7, g_10), (m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_15, s_15, 5, g_15), (m_21, s_21, 5, g_21), (m_16, s_16, 5, g_16), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3), (m_7, s_7, 4, g_7), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_13
  · exact lb_15
  · exact lb_21
  · exact lb_16
  · exact lb_22
  · exact lb_3
  · exact lb_7
  · exact lb_1
  · exact lb_2
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9c054e02a10d5080a84053e0a9b0937ac9b80cdc026c052a188167bd669a096c31a4ee5a76012f1896824b40222710f04878043c021610ef3853491e960534401500001 0x1f4581e45002a4c1d2400484c068401b15c1a15406a3e04a3d0292d029253134f3034b2d3472a34300a4f04a4b00a4700a4302a3f08a3b02a3708a332914f2814b25147221432113f2013b1c137191330892f0292b02927089230084f0284b00847008430483f1803e0683b0483706833068320482f0282b0282a0282702826008230481f0681b048170681305b44152400684000b5e00b5a00b5600b5206b4e06b4d08a4908a4101a3d04a3901a3504a311614d141450393d05939039350593106849068410183d02839018350283100c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f08b4b02b4708b4300a5f00a5b00a5700a533d24f3b24b372473324308a3f02a3b02a3708a330095f0095b00957009530494f3214e0694b0494706943069420493f0493d0293b0293a0293702936049350492f0692b04927069230085f0085e0085d0085c0085b0085a0085700856068551705400853008520684f1304e0684b0184a068470184606843068420483f0483e0483d0682f0582e0682b0382a068270382606823058220281f0281e0281d00a5e00a5a00a5600a5207a4e01a4a01a4607a4204a3e04a3d05939059310292d0592902925059210484e078420483d048350382d028290382502821048190481100c5f00c5b00c5700c5300b5f00b5b00b5700b5307b4f07b4b07b4707b4300a5f00a5b00a5700a5303a4f05a4b03a4705a4303a3f05a3b03a3705a330095f0095e0095b0095a009570095600953009520494f0794e0494b0194a049470194604943049420493f1113e0493b0293a049370293604933049320492f0592e0492d0085f0085b00857008530484f0484e0484b0484704843078420483f0483b04837048330382b0382a048290382703826048230482103817038160381500b5e00b5a00b5600b5203b4e03b4d02a3d08a3902a3508a310394d039450393d0193903935019310392e0792206849068410183d0583901835058310381e0381200c5f00c5b00c5700c5300b5f00b5b00b5700b5308b4f07b4b07b4708b4300a5f00a5b00a5700a5303a4f03a4b03a4703a4303a3f03a3e03a3b03a3703a3308a320095f0095b00957009530494f0694b04947069430493f0693b04937069330392f0392e0492d039270392503923039220085f0085e0085b0085a008570085600853008520384f0f04e0384b0184a038470184603843038420383f0883e0383b0283a038370283603833038320382703826038250381f0581e0381d01a580b25002a480824003a3c0d23803a34052300593803934068380483403a340293400c5e00c5207b490b34103a4d03a450095e0095a00956009520394e0394d0a13e0293a02936051320192e0392a03926019220484d048450382e038220481d01819048150181101934048340095c06154039240481400b5e00b5208b4e0834203a3d03a350095e0095a00956009520714e0194a01946051420393e0393d0292e0392a03926029220483d0483503829048210481d02819048150281100c5f00c5b00c5700c5300b5f00b5b00b5700b5308b4f07b4b07b470c34300a5f00a5e00a5b00a5a00a5700a5600a5300a5203a4f03a4e03a4b01a4a03a4701a4603a430924203a3f03a3e03a3b02a3a03a3702a3603a33042320095f0095b00957009530394f0394b03947039430393f0393b03937039330392f0392e0392d0085f0085b00857008530484f0484b04847048430483f0483b04837048330382f0382e0482d0381f0381e0381b0381903813038120481107b4f07b4b07b4707b4308a4f08a4b08a4708a4307a3f07a3b07a3707a330094f0494b00947009430393f0593b03937059330392f0892e0592b0392705923059220084f0384b00847008430483f0783e0683b0483706833068320482f0682b04827068230481f0381b038170081300c5f00c5b00c5700c5300b5f00b5b00b5700b5307b4f07b4b07b4707b4300a5f00a5b00a5700a5303a4f05a4b03a4705a4303a3f08a3e05a3b03a3705a3305a320095f0095b00957009530494f0794e0694b0494706943069420493f0693b04937069330492f0492d0392b0392a0392703926049250085f0085e0085d0085c0085b0085a0085700856058550205400853008520584f0784e0584b0184a058470184605843058420583f0883e0583b0283a058370283605833058320482f0482e0482d0381f0381e0381d00b4f00b4b00b4700b4300a4f00a4b00a4700a43c123fbf23bb9237b42330094f0094b0094700943b313fb113ba4137911338b12f8912b87127861230084f0084b00847008438003f7e03b7c0377b0337202f6602b3e027120231001f0e01b03017010130001f 17 131071 7 127 11 2047 20 1048575
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc35ec88b20278a9a0a386861199066018825e093882c44a022800a0028007061c00700180860018006001604207080018104041000008000 0x18be0316c062b80c53016be02d7805ad80b5a056b394d6005ab80b56016a602d4805a880b500569e0ad3815a581b4a0569390d2015a381b46056878cd0815a0dc340014be0296c052b80a530549e0a92c152382a430547e0a8f8151e8095f012b60255c04a9d914faa2972c51e08a18293f0527c0e4f6009e0293b052720a4dc149a8293305264164c5f8980292f052560a49c14918085f010b602168042b80856010a61213c242584847090860a0fc141f0483d0505e0a0b8141582829050460a08824108481f090361205c24098086c420c8581700c2a0384c0d0901e1101c200692809248021b100320583c07068060b034143c024030407c13054220085c3a0a8541300c1a0582c070487d160062801a4c03098e95a006b002b5c726a01257034a80086c380c8e01700c2c018540d0a0501300c220582c07048d8170d02a0095c342a8029b1a9320086c320c8160b03414340240b0401ad3825a682a3d0546a02174042d008560d0aa601500c25018460906c1a0d424170482d0b03c16048342400844054b81294178ae2e150090b80a141609c2b134482809cd7131a802a5c094a08c500242e02850486808c950340c04814 14 16383 7 127 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb03946b9b2e40b806b8aae02b80ac0a88a9c1a586960240690022868a022808419d107209b066c01b0066199806211880600941028a0028 0x2572f0aa4314c052881a060240a00b4f0169602d1c05a180a4f014960291c052182a3f054760a8dc15198094f012960251c04a18293f052760a4dc1499e212fc22577c49ee8918084f0109602128042380846010860a0fc141f0283b0106e0a0cc14190482f090561209c24118481f090361205c240982a44b66d002d800dac5a350056981ed2015a203b4007278164c015200292cb08d0031800e2c574500749816902b0a60194805288065000dac503501569148d001c9e05930056b938d404d2e52250090b81a142912c00a5005480068c0149001820a08b00314015a64d340090981a10271ac00b500369134d001c9e05930a8ad00358299b400b60056b806d600daa51350036913cd00152e4c25007278164c0242e068508a278264d004ae47154862980a4d0340c048148a6b120d400da44734007278164c2292c00a50034900a4b219a005930948d0031800e2c49450074981690004b646164882980a52014a205940842780a4d0340c048140169e02d2c05a380b430149e0292c052380a430547e0a8ec151b82a330129e0252c04a3809430727e0e4ec1c9b839330525e0a4ac1493829230109e0212c0423808430907e120ec241b848330505e0a0ac0413828230703e0e06c1c0b838130169e02d2c05a380b430149e0292c052380a430547e0a8ec151b82a330129e0252c04a3809430b27e164ec2c9b859330525e0a4ac1493829230109e0212c0423808430907e120ec241b848330505e0a0ac0413828230903e1206c240b84813 14 16383 6 63 11 2047 19 524287
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8927c0c79bd92b6515a022c4196200b08155c52ae015602a70840e59fa18fd007c843e401f200f704768a3ac11d600e114639a1f258a8a02c500326018000c0006000006 0x317c062d80c57018a602d7c05ad80b57016a606d3c0da581b490368e06d0c45a080a5f014b60295c052981a4f034960691c0d2187a3f0f4761e8dc3d198095f012b60255c04a98194f0329c125340ca3819450328606508249f8693b0926e1a4cc24978692b0924e1a48c042f8085e010ba02170042d8085a010ae021580c2aff054010a6021480c23818460308a060fc441f0183b03074060dc141b0183303064060bc2c170182b030540609c1c1301823030440607c340f0181d016bc02d480da501b46014bc02968052b00a520349c069280d2301a420347c068f43c9c879310725a164a41c92859210309c061240c21048410907a120d42416828290904a0a084062f80c5e018b603168062b80c56018a60314805af80b5b016ae02d4c0da781b4e0369a0297c052d80a57014a60693c152681a4b034920691c0d2281a43fa482068fc0d1d81a37034660257c04ad80957012a60653c1ca68194b032920651c0ca2819430b282064fc0c9d81937032661e4bc3c95879270f2460217c042d80857010a60613c0c270484d0307e060f80c1d8183903066060c824188482f090561209c24118481f090361205c240980c5f018b60315c062980b5f016b602d5c05a988b4f0369622d240da388b43116820297c052d80a57014a61e93c0d2581a470f486228fc3d1d88a370f4660257c04ad8095a012ae0255804a98494f0929a0652c0ca5019470328c12514249f8893e0d276124dc3499869320925e1e4b83495849270d2461a488042f8085e010b602168042b80856010a60214824278484e0909a1a0fc441f0683b050741a0dc141b068330d0641a0bc2c170682b070541a09c1c13068230b0440607c0c0f0181d07498129203d2203a4009278064e0449a019300d030120500d1a7856801ac00ad73b9a808a5c034b00695025280485c0d0a0168d004b675164e82980a510249e0593811268124c0062f80c5b018ae0314c05af80b5b016ae02d4c15a788b4b0568e22d0c052f80a5e014b602968052b80a56014a602948252788a4e0949606928252381a460948612908251f86a3e0947a0257c04ad80957012a7e853fc8a5f6147e6286224fc149d8293711266124bc1c968492b0b2521249c1c9284923092420217c042d80857010a61213c24270484b0908e1210c44210283b05074120e4141b8283609066120c41413828260504a1207c240d84817090260e13014240784405080160b01c120182c05051c00900c1001a4003099b95a006b002b5cda6a01257034a86c05c030b00615014280582c07048029b351320692809248160f01c1a0582c05051a4090141000b5e016b402d5805a902b4e0569a0a934152282a3d034720a8d40d188393d0b2720e4d42c988085a010ac1a12434208183d0d072060d434188282e050440317c062d80c57018a602d7c05ad80b57016a60ad3c15a582b47056860297c052d80a57014a7c493f7925eb247d04860a8fc151d82a37054660257c04ad8095a012ae0255804a98494f0d2961251c34a18293f0527c124f4149b82935052660a4c824978692b0924e1a48c042f8085e010b602168042b80856010a6021481427e704e0509606128142381846050860a108141b828360506a0a0bc2c170282b050540a09c1c1302823050440a07c340f0281d0569e0ad2c15a382b431349e2692c4d2389a430147e0a8ec051b80a33b629f6052e98a3ca1430527e0a4ec149b829331325e264ac4c93899230909e1212c2423848430507e0a0ec041b828330905e020ac0413808230903e1206c240b848130169e02d2c05a380b430149e0292c052380a430347e068ec0d1b81a330129e0252c04a3809430527e0a4ec149b829330325e064ac0c93819230109e0212c0423808430507e0a0ec041b828330305e060ac0c13818230903e1206c240b84813018bc03168062b00c520569a0ad2415a282b41014bc02968052b00a520549c0a9340d1f02a3a0546c068cad0a6d71499e28b245041c96859290724a16484042d008560909a121242422848410507c0a0c82416818290904a0608701ac00b500569134d00241e06830 17 131071 7 127 11 2047 19 524287
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf005f802fa057d00be805f402f9037907bc805e206f003622cab0c4bb3e541329028e8c46c122522eb4f6b152bb3d3f3c7b492968938249a04411820800f2242a9e002a 0x9e0289d0249604001b5c03b509925c982500395c0195095040962409515400b4f03b4b00b4700b43a324fa224b9f2479c24307a3f01a3b01a3707a330094f0194b00947009430393f0193b0193a0193701936009330392f8d12e0592b0392705923059229b04f9a04b97047940430783f0183b01837078337502f6a02b46027350230581f0381b038170581307b4e07b4200a5e00a5a00a5600a5203a4e01a4a01a4603a4205a3e05a3d05939059310292d0192902925019217403d420350482d06829048250682100c5f00c5b00c5700c5300b5f00b5b00b5700b5307b4f01b4b01b4707b4300a5f00a5b00a5700a5303a4f03a4d01a4b01a4a01a4701a4603a4503a3f8c23e05a3b03a3705a3305a320095f0095e0095d0095c0095b0095a0095700956059559315400953009520394f0394e0394d0593f9213e0593b0293a059370293605933059320192f0192e0192d0085f0085b00857008530784f0184b01847078437303f6803b41037330330582f0382b03827058230581f0481d0581b06819058170481505813058118f35c01b5405b4c01a3c05a3801a3403a30059280392400a440392400b5e00b5a00b5600b5203b4e03b4d07a498f24101a3d05a3901a3505a310394d039450293d01939029350193103929039210483d0683904835068310193a019360592e0392d01a4a01a4605a3e03a3d0095d0095a00956059558d1540394e0394d0293a029360392605925068190581100c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f07b4b02b479034300a5f00a5e00a5b00a5a00a5700a5600a5300a5203a4f8e24e03a4b01a4a03a4701a4603a4303a4203a3f05a3e03a3d0095f0095b0095a0095700956009530394f0394e0394b03947039438c1420293b0293a03939029370293603933039310292702926029250085f0085b00857008538104f0784b07847088430883f0283b02837088330382f0382d0382b06829038270482503823038210381f0381b0381903817038130881107b4f07b4b07b4707b4300a4f00a4b02a4700a4302a3f02a3b02a3702a330094f0594b00947009430393f0593b03937059330292f0292e0092b0292702923029220884f0884b08847088430783f0783b07837078330282f0282b02827028230581f0381b038170581300c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f02b4e02b4b02b4702b4307b4200a5f00a5b00a5700a5303a4f05a4b03a4705a4302a3f02a3e03a3d02a3702a3502a3302a320095f0095e0095d0095c0095b0095a0095700956029558a15400953009520294f0794e0294b0194a029470194602943029420293702936029350292f0592e0292d0085f0085b00857008530784f0784b07847078430283f0283b02837028330582f0382b03827058230281f0281d0281b068190281704815028130281100c5e00c5202b4d02b4500a5e00a5a00a5600a5202a4e02a4d01a3e02a3a02a3601a320394d039450293e0293902932039310392d01929039250192107849088410482d06829048250682100c5f00c5b00c5700c5300b5f00b5e00b5b00b5a00b5700b5600b5300b5202b4f02b4e02b4b01b4a02b4701b4602b438834200a5f00a5b00a5700a5302a4f02a4b02a4702a4302a3f02a3e02a3d0095f0095b00957009530394f0394b03947039430293f0293e0393d0292f0292e0292b029290292302922039210085f0085b00857008530884f0784b07847088430283f0483d0283b02839028370283502833068310282f0282b02827028230381f0381b038170381300c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f07b4e07b4b02b4707b4307b4200a5f00a5b00a5a00a5700a5600a5303a4f07a4e05a4b03a4705a4305a4203a3f03a3d02a3b02a3a02a3702a3603a350095f0095e0095b0095a009570095600953009520594f0794e0594b0194a059470194605943059420393f0393e0393d0292f0292e0292d0085f0085b00857008530784f0784b07847078430883f0283b02837088330582f0382b088290382705823058210581f0481d0581b068190581704815058130581106c5c8434802b4402a4c06a4802a4404a40068280482400a340482408b4e8434200a5e00a5a00a5600a5206a4e01a4a01a4606a4204a3e04a3d0392d05929039250592104849048410483d048350182d02829018250282104a4c03a488224403a40059480394406828048240781000c5f00c5b00c5700c5300b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f06b4e04b4d00a5f00a5b00a5700a5308a4f01a4b01a478524304a3f02a3d04a3b8323904a3702a3504a3304a310095f0095b00957009530794f0194b01947079430493f0393d0493b05939049370393504933049318112f0792b08927079230085f0085b0085a0085700856008530184b0184a04849018470184604843048410183701836018350482f0482e0482b0482704823320220481f0481e0481b04817048130781200b4f00b4b01b4700b4308a4f08a4b08a4708a4301a3f01a3b01a3701a330794f0794b07947079430193f0193b01937019330792f0792b07927079230084f0684b00847008430183f0183e0083b0183701833018320482f0682b04827068230481f0681b0481706813 17 131071 7 127 11 2047 20 1048575
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xda54682a3175577a8b1554e1566b0b32869802cb41a0d9ae14b6a0d2bb2d355086a839d31ce00e700738038431c200db0c57ac21d40bea008ae0302018000c0006000006 0xb4f01b4b00b4700b4301a4f01a4b00a4701a4302a3f00a3b00a3700a330194f0194b01947019430793f0793b07937079330292f0292b02927029230184f0184b01847018430883f0883b08837088330282f0282b02827028230781f0781b078170781300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430293f0293b02937029330192f0192b00927019230084f0084b00847008430383f0383b03837038330182f0182b01827018230281f0281b028170281300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3e01a3b00a3701a3301a320094f0094b00947009430193f0193b01937019330292f0292b02927029230084f0084b00847008430183f0183b01837018330282f0282b02827028230581f0581b058170581300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430293f0293b02937029330192f0192b00927019230084f0084b00847008430483f0483b04837048330182f0182b01827018230281f0281b028170281300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3900a3701a3302a310094f0094b00947009430193f0193b01937019330292f0292b02927029230084f0084b00847008430183f0183b01837018330282f0282b02827028230681f0681b068170681300c5f00c5e00c5b00c5a01c59be45800c5700c5600c5300c5200c5100c5000b5f00b5b00b5700b5301b4f01b4e01b4d00a5f00a5b00a5700a5301a4f01a4e02a4d01a3f01a3e01a3b01a3901a3301a3202a310095f0095b00957009530194f0194e0394dbd14c0194b019490194701945019430194205941bc1400193f0193b01937019330292f0292b02927029230085f0085b00857008530184f0184e0484dbb04c0184b018490184701845018430184206841ba0400183f0183b01837018330282f0282b02827028230781f0781b07817078138f25c07a4c05a3c079380393402b4801b4005a3c079400392c0792008a5c8424c06a3c088380483401b5802b5006a3c088500482c0882000c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f02b4d01b4b01b4a01b4701b4602b4500a5f00a5e00a5b00a5a00a5700a5600a5300a5202a4f02a4e02a4d01a3f01a3e01a3d0095f0095b00957009530794f0194b01947079439013f0293b07939029370793307931b812f0392d0792b05929b71270392507923059210085f0085b00857008538504f0184b088490184708843088410883f0283b0283708833b602f0482d0882b06829b50270482508823068210781f0881b0c0170781300c5f00c5b00c5700c5300b5f00b5e00b5b00b5a00b5700b5600b5300b5203b4f05b4e03b4d00a5f00a5b00a5700a5307a4f01a4b01a4707a4303a3f02a3d03a3b07a3903a3702a3503a3303a310095f0095b00957009530194b0194a03949019470194603943039410193701936019350392f0392e0392b0392703923079220085f0085b00857008530784f0184b01847078430383f0383d0383b06839038370483503833038317a02f7102b590273d0230381f0381b038170381301b4a01b4600a5e00a5a00a5600a5201a4e01a4a01a4601a4201a3e01a3d0095a009560194e0194205939059310292d0592902925059210482d06829048250682100c5f00c5b00c5700c5300b5f00b5b00b5700b5301b4f01b4b01b4701b4300a5f00a5b00a5a00a5700a5600a5301a4f01a4e03a4d01a4701a4501a4301a4203a3f05a3b03a3705a330095f0095e0095b0095a009570095600953009520194701946019450193fb213e0193b0193a019370293601933019320192f0592e0192d0085f0085b00857008530184f0184b01847018437903f6f03b550373b0330582f0382b03827058230181f0181d0181b068190181704815018130181100b4f01b4b00b4700b4301a4f01a4b01a4701a430aa3f0aa3b0aa370aa330194f0194b00947019430393f0093b00937009330392f0392b03927039230184f0184b01847018430a83f0a83b0a8370a8337802f6e02b540273a0230381f0381b038170381300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430193f0193b00937019330292f0292b02927029230084f0084b00847008430183f0183b01837018330282f0282b02827028230381f0381b038170381300b5e00b5a00b5600b5201b4e01b4a01b4601b4200a5e00a5a00a5600a5201a4e01a4a01a4601a4201a3e01a3d0095a009560194e019420393d0393903935039310392d0292903925029217703d6d0394c035390310482d068290482506821ab35800b5001b484d3400393c059300085ca90541504c018440582c0382400b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b0094a0094700946009430193f0193e0193b0093701933019320392f0392b03927039230084f0084b00847008430183f0183b0183701833ad02fac02baa027a80230381f0381b038170381300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430493f0493b04937049330192f0192b01927019230084f0084b00847008430383f0383b03837038330182f0182b00827018230381f0381b038170381300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430193f0193b00937019330392f0392b03927039230084f0084b00847008430183f0183b01837018330682f0682b06827068230381f0381b038170381300c5f00c5e00c5b00c5a01c59b045800c5700c5600c5300c5200c5100c5000b5f00b5b00b5700b5301b4f01b4e01b4d00a5f00a5b00a5700a5301a4f01a4e02a4daf24c01a4b01a4901a4701a4501a4301a42ae241a724001a3f01a3b01a3701a330095f0095b0095a0095700956009530194f0194e0394d0193f0193e0193b019390193301932039310392f0392b03927039230085f0085b00857008530184f0184e0484da604c0184b018490184701845018430184206841a50400183f0183b01837018337602f6b02b4b027370230381f0381b0381703813059480094401b5c03b500395c01950a105ca0050 17 131071 7 127 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x31cb966004b 0xc5f00c5b00c5700c5300b5f00b5e00b5b00b5a00b5700b5600b5300b5202b4fc034e02b4d00a5f00a5b00a5700a5301a4b01a4a02a4901a4701a4602a4302a4101a3701a3601a350095f0095b00957009530794f0194b01947079430293f0293d0293b05939029370393502933029310292f0292b029290292702923079210085f0085b00857008530884f0184b01847088430283f0283d0283b06839028370483502833028310282f0282b02827028230781f0881b088170781302b4d00b4a01b4601b4500a5e00a5a00a5600a5201a4e02a4d00a3e00a3d02939079310392d05929039250592101849088410482d06829048250682100c5f00c5b00c5700c5300b5f00b5b00b5700b5301b4f01b4e02b4d01b4701b4501b4301b4200a5f00a5e00a5b00a5a00a5700a5600a5300a5201a4701a4601a4501a3fc023e01a3d0095f0095b00957009530194f0194b01947019430793f0293b02937079330192f0192d0192b05929019270392501923019210085f0085b00857008530184f0184b018490184701843088410883f0283b02837088330182f0182d0182b06829018270482501823018210781f0781b0781707813 14 16383 7 127 11 2047 20 1048575
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_6 (Nat.sub p 192)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x51fe023e0147775162e8a65d140ba09974100051bda92fb524f6a0bed41380a330127f644f8049dd2c58a54994a906a017d402bab6b15009ea42a54023a54814a1329420009379449f2892e802e500509448f3a0a274124a2439409f2812e612e4c2509408f2c90254aa4a043922a9244f80499c63438f4831893a34aa461420125f145500495c43420124e0248e0521c2342814730491204978083f7f0a8020edf5208083701066e653dcca5bbd68776a0e651dd0b23a14c73286020bd9d27b802467496d95a1b1a83605c6748ed2991a41233a436709c020acfdac1fb483f684ba4bd7495b03585d24ebc55174919fb405a6d0b4d40fca7ab468568a0ac530fca5a65684c6d0a496131a8284584c6809ad6135a0262503f28e851a10a2823b504768084591152c2114c43680844f0fca19f93c3f2600209c4d279e02413496715a0e1a81c05c1348e6c170d1321a024134862653861a78c34b2e2b85c54061a3959382b26830d0c60a78c14b266b84cd4060a392340234a83050c609f8c13b1d8b03b14075200c1371a2b83455060998c03e130a82853455200a1451309c0208c449f0081f0f09c0206c351c023430a682144f8112102b420529c0c55014a1022320102e0415004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 194 bds_28 (dagTraceF m_28 s_28 8 f_28) (cur_28 0) s_28 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 194 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := nj_28_6
theorem lb_28 : LowerBin m_28 s_28 g_28 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xcccccccccccccccc
def s_29 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_29 : Nat := 0x4040c004c0ccc
def ep_29 : Nat := 0x4808c00000040800000c8000040008004c00c00004040c00080c0000000000000000000004040000400000
theorem epk_29 : ep_29 = edgePack 0xcccccccccccccccc g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 7, g_10), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_17, s_17, 5, g_17), (m_23, s_23, 5, g_23), (m_18, s_18, 5, g_18), (m_24, s_24, 5, g_24), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6), (m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_14
  · exact lb_17
  · exact lb_23
  · exact lb_18
  · exact lb_24
  · exact lb_4
  · exact lb_6
  · exact lb_1
  · exact lb_5
theorem sub_29 : ∀ b ∈ bds_29, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xef44f760ba331d180e684f2c1385239b4fc31557b3e9f3d2b498168bd669a096c31a4ee5a76012f1896824b40222710f04878043c021610ef3853491e960534401500001 0x1d35c01b5406b4c01a3c06a3801a3404a30068280482400a440482400b5e00b5a00b5600b5204b4e04b4d08a491d24101a3d06a3901a3506a310393d0593903935059310484d048450283d018390283501831048290482103a4c04a481b24403a4005928039240684804844078100193a019360692e0492d01a4a01a4606a3e04a3d0085d0085a0085606855190540484e0484d0283a0283604826068250581e0581200c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f08b4b02b471e34300a5f00a5e00a5b00a5a00a5700a5600a5300a5204a4f1c24e04a4b01a4a04a4701a4604a4304a4204a3f06a3e04a3d0095f0095b00957009531a14f0794b08947079430793f0293b02937079330492f0392d0492b05929049270392504923049210085f0085b0085a0085700856008530484f0484e0484b0484704843180420283b0283a04839028370283604833048310282702826028250481f0481e0481b04817048130781208b4f08b4b08b4708b4300a4f00a4b02a4700a4302a3f02a3b02a3702a330794f0794b07947079430793f0793b07937079330292f0292b02927029230084f0684b00847008430483f0683b04837068330282f0282e0082b0282702823028220481f0681b048170681300c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f02b4e02b4b02b4702b4308b4200a5f00a5b00a5700a5307a4f07a4b07a4707a4302a3f02a3b02a3702a330095f0095b00957009530494f0694b04947069430293f0293e0493d029370293502933029320492f0692b04927069230085f0085e0085d0085c0085b0085a0085700856028551605400853008520284f0884e0284b0184a028470184602843028420283702836028350282f0582e0282b0282a028270382602823028220281f0681e0281d00c5e00c5202b4d02b4500a5e00a5a00a5600a5202a4e02a4d01a3e02a3a02a3601a3207949079410392d0592903925059210484d048450283e0283902832048310482d01829048250182100c5f00c5b00c5700c5300b5f00b5e00b5b00b5a00b5700b5600b5300b5202b4f02b4e02b4b01b4a02b4701b4602b431434200a5f00a5b00a5700a5302a4f02a4b02a4702a4302a3f02a3e02a3d0095f0095b00957009530794f0794b07947079430293f0393d0293b02939029370293502933059310292f0292b02927029230085f0085b00857008530484f0484b04847048430283f0283e0483d0282f0282e0282b028290282302822048210481f0481b048170481300c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f08b4e08b4b02b4708b4308b4200a5f00a5b00a5700a5308a4f07a4b08a4707a4307a3f02a3b02a3707a330095f0095b0095a0095700956009530494f0894e0694b0494706943069420493f0493d0293b0293a0293702936049350492f0792e0692b0492706923069220085f0085e0085b0085a008570085600853008520684f0884e0684b0184a068470184606843068420483f0483e0483d0682f0582e0682b0382a068270382606823058220281f0281e0281d00b5e00b5a00b5600b5204b4e04b4d02a3d07a3902a3507a3105949059410193d0593901935059310484d048450383d0183903835018310482e07822048190481100c5f00c5b00c5700c5300b5f00b5b00b5700b5307b4f07b4b07b4707b4300a5f00a5b00a5700a5303a4f05a4b03a4705a4303a3f05a3b03a3705a330095f0095e0095b0095a009570095600953009520494f1114e0494b0194a049470194604943049420493f0793e0493b0293a049370293604933049320492f0592e0492d0085f0085b00857008530484f0484b04847048430483f0483e0483b0483704833078320382b0382a048290382703826048230482103817038160381500a5e00a5a00a5600a5208a4e01a4a01a4608a4203a3e03a3d0394e079420393d039350392d02929039250292106839068310282d0582902825058210381e0381200c5f00c5b00c5700c5300b5f00b5b00b5700b5307b4f08b4b07b4708b4300a5f00a5b00a5700a5303a4f03a4e03a4b03a4703a4308a4203a3f03a3b03a3703a330095f0095b00957009530494f0694b04947069430493f0693b04937069330392f0392e0492d039270392503923039220085f0085e0085b0085a008570085600853008520384f0884e0384b0184a038470184603843038420383f0f03e0383b0283a038370283603833038320382703826038250381f0581e0381d01a580b25002a480824003a3c0d23803a340523005938039340683804834029340483400c5e00c5208b490b34103a4d03a450095e0095a00956009520394e0394d0a13e0293a02936051320192e0392a03926019220484d0484503829048210481d01819048150181103a34019340095c06154039240481400b5e00b5207b4e0834203a3d03a350095e0095a00956009520714e0194a01946051420393e0393d0292e0392a03926029220483d048350382e038220481d02819048150281100c5f00c5b00c5700c5300b5f00b5b00b5700b5307b4f08b4b07b470c34300a5f00a5e00a5b00a5a00a5700a5600a5300a5203a4f03a4e03a4b01a4a03a4701a4603a430924203a3f03a3e03a3b02a3a03a3702a3603a33042320095f0095b00957009530394f0394b03947039430393f0393b03937039330392f0392e0392d0085f0085b00857008530484f0484b04847048430483f0483b04837048330382f0382e0482d0381f0381e0381b0381903813038120481108b4f08b4b08b4708b4307a4f07a4b07a4707a4307a3f07a3b07a3707a330094f0494b00947009430393f0893e0593b0393705933059320392f0592b03927059230084f0384b00847008430483f0683b04837068330482f0782e0682b0482706823068220481f0381b038170081300c5f00c5b00c5700c5300b5f00b5b00b5700b5307b4f07b4b07b4707b4300a5f00a5b00a5700a5303a4f08a4e05a4b03a4705a4305a4203a3f05a3b03a3705a330095f0095b00957009530494f0694b04947069430493f0793e0693b0493706933069320492f0492d0392b0392a0392703926049250085f0085e0085d0085c0085b0085a0085700856058550205400853008520584f0884e0584b0184a058470184605843058420583f0783e0583b0283a058370283605833058320482f0482e0482d0381f0381e0381d00b4f00b4b00b4700b4300a4f00a4b00a4700a43c123fbf23bb9237b42330094f0094b0094700943b013fae13bac137ab133aa12fa812b9b127861230084f0084b00847008437d03f7103b490371f0331702f1502b13027120231001f0e01b03017010130001f 17 131071 7 127 11 2047 20 1048575
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb411640ac805900b201581ab005600aa055402a805500a903441e8805081a00340027814f009e013c026034c0098012c09a9634816900ce093cc004f 0x14d9009900436250640b0581a0a1f812058200d090021100dae04b50762b8e8540242e0185070250dc49180a001b5c096a0cc97191282f140090b80614181202f2540d0301205159ac2a35003690a4d00241e068304e2b89855005a784b4b0168e02d0de927bc24b7248ed890c451f81a3b0346e228cda8a7b414b6228eb850c449f8193b0326e224cd6897ac12b5024e9448c04278184b0108e0210c241f8183b03074060dc0c1b008330905e640b83415848270d0461a088240f8681b0902e1a04c2d1a223400d06022d3845a100a5e014b402958052904a4e0349406918252106a3e0d47a8c4f5089a8392d0b2520e4942c90868390d0620a0b40c1482825030420317c062d80c57018a602d7c05ad80b57016a622d3c0da581b47116860297c052d80a57014a62293c0d2581a4711487208fe311dc22377c4660257c04ad80957012a61253c24a68194b032940651c0ca3049450927e604f8349d849370d2661a4c824978692b0924e1a48c042f8085e010ba02170042d8085a010ae02158342aa4054010a60214824278484e0909a1a0fd001f0683b050741a0dc141b068330d0641a0bc2c170682b070541a09c1c13068230b0440607c0c0f0181d 15 32767 7 127 11 2047 19 524287
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb15aa1b3c36780c90d92030c36180c3017a1ab485582a50d4a029404f869f0136126c04c828920655ca84150020143c086030a04042008000810002 0x6156801ac00ad7301a803a5c0b4a17c5700cac01954052a006d62c9a80ab48b6680120f0341802b5cae6a026972d9280395c0b2a16c960052802a400346006480141059458018a00ad32b1a00394c0b2815cd6005a801b48ac680120f034185d56801ac170da005b002b5c036b006d52d1a801b48b06800a972a9280395c0b2a0120f034184e14c152880257280aa4c14c032681a060240a4e458a28a00a93281200394c0b28138d6005a801a3c03279309002ca05356801ac00ad7291a803a5c0b4a0025b278b24d15c032b0065502ca84b14c032881a060240a00c5f018bc0316c062d01c59e08b00315c062b00c53018a403144062800b5f016b602d5c05a981b4f0369c06d34052f80a5b014ae0294c0d2781a4e0549bbc9300d2581a490348e069140d2181a42dc4839c9000d1f81a3b0346e068cc04af8095b012ae0254c0ca78194e0729b985300ca5819490328e065140ca1819420b283945000c9f8193b0326e064cf1097de12ba824f2848c042f8085b010b40215c042b008530309e0613824268183f0307c060ec0c1c8183303064120c424178482b0904e1208c240f8481b0902e1204c04362d064460980a1101c1e068380f0680e0c0349404924010d8b01902c1e03834050581a0a238120282056078260d0042e29054440980a0d02c1603824566b002d400da40283c8a8d0031800e2c44450092981a500043628064860980a120142206840420780a0d02c1603824820b89815004ae26154 15 32767 7 127 11 2047 19 524287
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xee88c94bc606c600c404c400c400c302be0abd02bd00b80aab1a85cb71a85da84aa64a804a804a804786478044862eac1aa806a806800601010a010001000002 0x96c801647f15c019540494c05948089440494000c5f00c5b00c5700c5300b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f06b4e04b4d00a5f00a5b00a5700a5308a4f01a4b01a4708a4304a3f02a3d04a3b08a3904a3702a3504a3304a310095f0095b00957009530894f0194b01947089430493f0393d0493b05939049370393504933049318512f8412b811277e1230085f0085b00857008530184b0184a04849018470184604843048410183701836018350482f0482e0482b0482704823088220481f0481b04817048130383c0183807834018300582c038240282c018287b0240182002b400283c7946800c6001c58784500494c069407704c0184802844018400582c0382400a6c7526406928049240583c038340582c01828740240182001b4a01b4600a5e00a5a00a5600a5201a4e01a4a01a4601a4201a3e01a3d0392d0592903925059210085a008560184e0184206839068310282d06829028250682100c5f00c5b00c5700c5300b5f00b5b00b5700b5301b4f01b4b01b4701b4300a5f00a5b00a5700a5301a4f01a4b01a4701a437c23f7a23b76237732330095f0095b0095a0095700956009530194f0194e0494d019470194501943019420493f0693b04937069330492f0692b04927069230085f0085e0085b0085a008570085600853008520184701846018450183f7203e0183b0183a018370283601833018320182f0582e0182b0182a018270382601823018220181f0681e0181d00b4f01b4b00b4700b4301a4f01a4b01a4701a430aa3f0aa3b0aa370aa330194f0194b01947019430a93f0a93b0a9370a9336412f6112b5d127531230184f0184b00847018430483f0083b00837008330482f0482b04827048230481f0481b048170481300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430193f0193b01937019330292f0292b02927029230084f0084b00847008430183f0183b00837018330282f0282b02827028230481f0481b048170481300b5e00b5a00b5600b5201b4e01b4a01b4601b4200a5e00a5a00a5600a5201a4e01a4a01a4601a4201a3e01a3d6313d6013955135521310392d0592903925059210085a008560184e018420483d0483904835048310482d0282904825028216b35800b5001b48563400483c068300095c691544c14c01944068180481400b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430193f0193b01937019336d12f6c12b6a127681230084f0084b0084a0084700846008430183f0183e0183b0083701833018320482f0482b04827048230481f0481b048170481300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430193f0193b01937019330392f0392b03927039230084f0084b00847008430183f0183b00837018330382f0382b03827038230481f0481b048170481300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430193f0193b01937019330592f0592b05927059230084f0084b00847008430183f0183b00837018330482f0482b04827048230481f0481b048170481301a346456800d6002b5c6335007a5c01a5801a5403a500395c0595001a300193c 16 65535 7 127 11 2047 20 1048575
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcaca8a894a8695760915f825f805f805f805c865c805c805b825984598059805980590155875580550154813eac32980b4f0904060606000581008a00800001 0xb4f00b4b00b4700b4300a4f00a4b00a4700a4302a3f02a3b02a3702a330094f0094b0094a0094700946009430293f0293e0293b0093702933029320392f0392b03927039230084f0084b00847008430283f0283b0283702833a402fa302ba10279f0230381f0381b038170381300b4f00b4b00b4700b4300a4f00a4b00a4700a4304a3f04a3b04a3704a330094f0094b00947009430293f0293b02937029330292f0292b02927029230084f0084b00847008430383f0383b03837038330382f0382b03827038230281f0281b008170281300b4f00b4b00b4700b4300a4f00a4b00a4700a4302a3f02a3b02a3702a330094f0094b00947009430393f0393b03937039330292f0292b00927029230084f0084b00847008430683f0683b06837068330282f0282b02827028230381f0381b038170381300c5f00c5b00c5700c5300b5f00b5e00b5b00b5a02b59a735800b5700b5600b5300b5200b5100b5002b4f02b4e02b4b01b4a02b49a634802b4701b4602b43a534202b419e34000a5f00a5b00a5700a5302a4f02a4b02a4702a4302a3f02a3e02a3d0095f0095b0095a0095700956009530394f0394b03947039430293f0293e0393d0292f0292e0292b029290292302922039210085f0085b00857008538104f7604b54047420430283f0283e0483d9d03c0283b0283902837028350283302832068319c0300282f0282b02827028230381f0381b038170381305b4e03b4d02a3d02a350095d0095a0095605955911540194a0194603936059350392e0392d0681905811059480094402a5c03a500395c029509705c96050940389303405a3e03a3d0292d029258b0408e35c8d35002a5c03a500395c029508a0408b3408a1549934f9834b953479234300a4f03a4b00a4700a4302a3f07a3b02a3707a330094f0294b00947009430393f9113e0593b0393705933059320392f0292b0292a0292702926009239004f8f04b8c047890438003f7503b4f037400330782f0282b02827078230581f0381b038170581300b5e00b5a00b5600b5205b4e05b4d07a4907a4101a3d03a3901a3503a3105949059410193d0293901935029317f04d4b0450483d06839048350683100c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f07b4b02b4707b4300a5f00a5b00a5700a5303a4f9a24e05a4b03a4705a4305a4203a3f03a3d02a3b02a3a02a3702a3603a350095f0095e0095d0095c0095b0095a0095700956059558815400953009520594f8714e0594b0194a059470194605943059420393f0393e0393d0292f0292e0292d0085f0085b00857008537e04f7304b4a0473e0430783f0283b02837078330582f0382b03827058230581f0481d0581b068190581704815058130581104a4c03a4807a4403a400494c029480894402940068180481402a448336800b6001b588235002b4c08b4802b4404b400483c0683005b44 16 65535 7 127 11 2047 20 1048575
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x862a204a87bea9dba871aa99c556661596866501591065ab3566095940959184c73d1caa3d53ce61e3072499511cf2c669a1052c2d28064a0062601800060001800030600c000006 0xb4f01b4b00b4700b4301a4f01a4b00a4701a4302a3f00a3b00a3700a330194f0194b01947019430793f0793b07937079330292f0292b02927029230184f0184b01847018430883f0883b08837088330282f0282b02827028230781f0781b078170781300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430293f0293b02937029330192f0192b00927019230084f0084b00847008430383f0383b03837038330182f0182b01827018230281f0281b028170281300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3900a3701a3302a310094f0094b00947009430193f0193b01937019330292f0292b02927029230084f0084b00847008430183f0183b01837018330282f0282b02827028230581f0581b058170581300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430293f0293b02937029330192f0192b00927019230084f0084b00847008430483f0483b04837048330182f0182b01827018230281f0281b028170281300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3e01a3b00a3701a3301a320094f0094b00947009430193f0193b01937019330292f0292b02927029230084f0084b00847008430183f0183b01837018330282f0282b02827028230681f0681b068170681300c5f00c5e00c5b00c5a01c59be45800c5700c5600c5300c5200c5100c5000b5f00b5b00b5700b5301b4f01b4e01b4d00a5f00a5b00a5700a5301a4f01a4e02a4d01a3f01a3e01a3b01a3901a3301a3202a310095f0095b00957009530194f0194e0394dbd14c0194b019490194701945019430194205941bc1400193f0193b01937019330292f0292b02927029230085f0085b00857008530184f0184e0484dbb04c0184b018490184701845018430184206841ba0400183f0183b01837018330282f0282b02827028230781f0781b078170781307a5cb224c05a3c079380393401b5802b5005a3c079500392c079201d25c08a4c06a3c088380483402b4801b4006a3c088400482c0882000c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f02b4d01b4b01b4a01b4701b4602b4500a5f00a5e00a5b00a5a00a5700a5600a5300a5202a4f02a4e02a4d01a3f01a3e01a3d0095f0095b0095700953b314f0194b079490194707943079410793f0293b0293707933b812f0392d0792b05929b71270392507923059210085f0085b00857008530884f0184b01847088431e03f0283b08839028370883308831b602f0482d0882b06829b50270482508823068210781f0881b0c0170781305c5cb234802b4402a4c05a4802a4403a40059280392400a340392407b4eb234200a5e00a5a00a5600a5205a4e01a4a01a4605a4203a3e03a3d03949039410393d039350192d0292901925029210482d06829048250682100c5f00c5b00c5700c5300b5f00b5e00b5b00b5a00b5700b5600b5300b5203b4f05b4e03b4d00a5f00a5b00a5700a5307a4f01a4b01a47b324303a3f02a3d03a3bb123903a3702a3503a3303a310095f0095b0095a0095700956009530194b0194a03949019470194603943039410193701936019350392f0392e0392b03927039239a1220085f0085b00857008530884f0184b01847088430383f0383d0383b06839038370483503833038311a02f0782b07827088230381f0381b0381903817038130881100b4f00b4b01b4700b4307a4f07a4b07a4707a4301a3f01a3b01a3701a330094f0594b00947009430193f0193e0093b0193701933019320392f0592b03927059230884f0884b08847088430183f0183b01837018330782f0782b07827078230581f0381b038170581300c5f00c5b00c5700c5300b5f00b5b00b5700b5301b4f01b4b01b4901b4701b4307b4100a5f00a5b00a5700a5301a4f01a4e03a4d01a4701a4501a4301a4203a3f05a3b03a3705a330095f0095e0095d0095c0095b0095a009570095601955af15400953009520194701946019450193f0793e0193b0193a019370293601933019320192f0592e0192d0085f0085b00857008530184f0184b01847018430783f0783b07837078330582f0382b03827058230181f0181d0181b068190181704815018130181100b5e00b5201b4a01b4600a5e00a5a00a5600a5201a4e01a4a01a4601a4201a3e01a3d0194e0194901942039410393d039350392d02929039250292107839088310482d06829048250682100c5f00c5e00c5b00c5a00c5700c5600c5300c5200b5f00b5b00b5700b5301b4f01b4e01b4d00a5f00a5b00a5700a5301a4f02a4d01a4b01a4901a4701a4501a43ad24101a3f01a3b01a3701a330095f0095b00957009530194f0194e0394d0193f0193e0193b019390193301932039310392f0392b03927039230085f0085b00857008530184f0484d0184b01849018470184501843068410183f0183b01837018330882f0782b07827088230381f0381b038170381300c5f00c5b00c5700c5300b5f00b5b00b5700b5307b4f01b4b07b4901b4707b4307b4100a5f00a5b00a5a00a5700a5600a5303a4f03a4d01a4b01a4a01a4701a4603a4503a3f07a3e05a3b03a3705a3305a320095f0095e0095b0095a009570095600953009520394f0394e0394d0593f0793e0593b0293a059370293605933059320192f0192e0192d0085f0085b00857008530884f0184b01847088430783f0783b07837078330582f0382b088290382705823058210581f0481d0581b068190581704815058130581100c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f07b4b02b4707b4300a5f00a5e00a5b00a5a00a5700a5600a5300a5203a4f07a4e03a4b01a4a03a4701a4603a4303a4203a3f05a3e03a3d0095f0095b00957009530394f0394e0394b0394703943079420293b0293a03939029370293603933039310292702926029250085f0085b00857008538504f7c04b62047480430783f0283b02837078330382f0382d0382b06829038270482503823038210381f0381b038170381300b5e00b5a00b5600b5202b4e02b4d02a4d02a4502a3d01a3902a3501a310095a0095605949059410193d0593901935059310292e029220483d06839048350683100c5f00c5b00c5700c5300b5f00b5b00b5700b5302b4f02b4b02b4702b4300a5f00a5b00a5a00a5700a5600a5303a4f05a4b03a4705a4302a3f02a3e03a3d02a3702a3502a3302a320095f0095e0095b0095a009570095600953009520294fa914e0294b0194a029470194602943029420293702936029350292f0592e0292d0085f0085b00857008538404f7a04b5e047460430283f0283b02837028330582f0382b03827058230281f0281d0281b068190281704815028130281102b4f02b4b02b4702b4309a4f09a4b09a4709a4300a3f02a3b00a3700a330394f0394b03947039430293f0293b00937029330392f0092b00927009238304f7904b5c047450430283f0283b02837028330982f0982b09827098230381f0381b038170381300b4f00b4b00b4700b4300a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b00947009430293f0293b00937029330192f0192b01927019230084f0084b00847008430283f0283b02837028330182f0182b01827018230381f0381b038170381300c5e00c5a00c5600c5202b4d02b4902b4502b4100a5e00a5a00a5600a5202a4e02a4d01a3e02a3a02a3601a320095a009560394d0394903945039410293e029320392d0192903925019218204d7804958045440410482d068290482506821a235800b5002b48563400393c059300085ca00542204c028440582c03824 18 262143 7 127 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x31cb966004b 0xc5f00c5b00c5700c5300b5f00b5e00b5b00b5a00b5700b5600b5300b5202b4fc034e02b4d00a5f00a5b00a5700a5301a4b01a4a02a4901a4701a4602a4302a4101a3701a3601a350095f0095b00957009530794f0194b01947079430293f0293d0293b05939029370393502933029310292f0292b02927029230085f0085b00857008530884f0184b01847088430283f0283d0283b06839028370483502833028310282f0282b028290282702823088210781f0781b078170781302b4d00b4a01b4601b4500a5e00a5a00a5600a5201a4e02a4d00a3e00a3d01949079410392d05929039250592102839088310482d06829048250682100c5f00c5b00c5700c5300b5f00b5b00b5700b5301b4f01b4e02b4d01b4701b4501b4301b4200a5f00a5e00a5b00a5a00a5700a5600a5300a5201a4701a4601a4501a3fc023e01a3d0095f0095b00957009530194f0194b019490194701943079410793f0293b02937079330192f0192d0192b05929019270392501923019210085f0085b00857008530184f0184b01847018430883f0283b02837088330182f0182d0182b06829018270482501823018210781f0881b0881707813 14 16383 7 127 11 2047 20 1048575
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_6 (Nat.sub p 192)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x51fe023e0147775162e8a65d140ba09974100051bda92fb524f6a0bed41380a33b148764d0ac51c8093faf2a8024eeb5208093701266024bea4a70092b9c6b138d2271a14f82f9f05744d627c13d00549f04738d02701e4e0300124f0e93a25a7c4b4b960b92c14225a3c98389306912d0e249f4484f890971ad7235a8448478b681145522421c39548729c0248df897bf12b826d104d41f893bf9647f2b8fc48c041fb923f7b048e48edde343bc5077098e48ddd1323a02472466e40f8041da54584a49894905a097b412b6b6b0d049da4aa341234a4809453128a031d68636a0944bd7eb42fb505f2b8944ad56b42ab685b4b0aad41662c2ab40566b0acd015528251274bad096d414228282404b2c89cd612cae262404b2989448c041b9023f47048408ed0e3421c5043098408dd042e1fa643f048408cc952792a4b3a2b87454095239b928372484a90c94a79294b324b86494094a3982402f4a84a50c94979292b296b052d40a5a012927262b84c5509491900542127a44d00849a9003e0106630d0c75208c24e1b4883053c642a0c0420105e2c15004158a3420104e0208c44a70081f0f07c0206c351c023430a682144f8112102b420529c0c55014a1022320102e0415004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 194 bds_29 (dagTraceF m_29 s_29 8 f_29) (cur_29 0) s_29 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 128 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_4 : treeBlockF 128 160 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_5 : treeBlockF 160 192 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_6 : treeBlockF 192 194 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nj_29_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_3 (fun _ h1 h2 => treeBlockF_at nb_29_4 h1 h2)
theorem nj_29_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_4 (fun _ h1 h2 => treeBlockF_at nb_29_5 h1 h2)
theorem nj_29_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_5 (fun _ h1 h2 => treeBlockF_at nb_29_6 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 194 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := nj_29_6
theorem lb_29 : LowerBin m_29 s_29 g_29 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f0f0f0f0f
def s_30 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_30 : Nat := 0x107050f030f0f0f
def ep_30 : Nat := 0x2080a000000040800000c000006000a000c0000000000000000000001020000030000000104050000000000
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f0f0f0f0f g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff00ff00ff00ff
def s_31 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_31 : Nat := 0x17003f005f00ff
def ep_31 : Nat := 0x4800c000000028000000a000000000000000000006000c000a000000120030000000000014000000500000
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000ffff
def s_32 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_32 : Nat := 0x153f00001fff
def ep_32 : Nat := 0xac000000000000000000000002a000000e00000040c00000e0000001030000010000000150000001000
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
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
def g_33 : Nat := 0x11170000135f0000
def ep_33 : Nat := 0x2480000000000000000000000060000004c000000060000020a000011120000130000001114000010500000
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff0000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_27, s_27, 5, g_27), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_18
  · exact lb_19
  · exact lb_20
  · exact lb_27
  · exact lb_4
  · exact lb_3
  · exact lb_8
  · exact lb_9
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x3300b8528188861a20680131c4c013004c01204450ca5c01a0001 0x1c5e0c5d0b5e0b5d0b4e1b490b420b412a5d6a592a556a51395d595939555951d05d4859305548510c5e0c526b5a2b561b4e1b4d2b451b420a5e6a5a6a560a521a462a451a3e1a3d392d592939255921782d4829782548211c590c510a5e0a5d3a550a525a4a3a4609563955194e594a59461942693e293a29366932092e092d881d4819881548116b5a2b561b4e1b420a5e0a525a4a3a463a3d2a3a2a362a35095e695a69560952194e594a59461942293e393d292e292d2839483138294821781d4819781548114c5e0c5d835d1b5933551b512a5d6a592a556a510a4d2a45395d895939558951085e085d084e484908420841483a2036282a2826881e48122a5c5250395c41500b500b401a500c5e645a34560c524b4e1b4d2a4d7a492a457a41394d594939455941193d3935485a2056184e184d183e483918321831782e4822381a38160b4f1b4bc3470b430a4f6a4b2a470a431a3fb23b2a371a33094fa14b39470943193f593b39371933392f292b29279123084f484b70470843183f483b10371833782f282b28274823881f381b38174813001f 14 16383 6 63 11 2047 16 65535
def f_33 : Nat → Nat × Nat := unpackForestF 0x342e8b471476252c491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 14 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 14 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 14 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 14 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff
def s_34 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_34 : Nat := 0x135f1fff
def ep_34 : Nat := 0xca000000000004c00e000000000020a0e0000000000130010000000000010501000
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 5, g_21)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_21
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 5 f_34) (cur_34 0) s_34 5 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 5 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x1117153f00000000
def ep_35 : Nat := 0x428000000000006002a000000000006040c0000000011121030000000001114150000000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_25, s_25, 5, g_25), (m_26, s_26, 5, g_26), (m_27, s_27, 5, g_27), (m_7, s_7, 4, g_7), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_24
  · exact lb_25
  · exact lb_26
  · exact lb_27
  · exact lb_7
  · exact lb_6
  · exact lb_8
  · exact lb_9
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x3300b8528188861a20680131c4c013004c01204450ca5c01a0001 0x1c5e0c5d0b5e0b5d0b4e1b490b420b412a5d6a592a556a51395d595939555951d05d4859305548511c590c510b5e0b5d2b550b526b4a2b460a562a551a4e6a4a6a461a420a3e0a3d392d592939255921782d4829782548210c5e0c525a5a3a561a4e1a4d3a451a42095e595a5956095219463945693e293a29366932192e192d881d4819881548110b5e0b526b4a2b465a5a3a561a4e1a423a3d2a3a2a362a35095e595a59560952194e694a69461942293e393d292e292d2839483138294821781d4819781548114c5e0c5d835d1b5933551b512a5d7a592a557a51395d595939555951094d3945085e085d084e484908420841483a2036782e4822381a38162a5c5250395c41500b500b401a500c5e645a34560c524b4e1b4d2a4d6a492a456a411a3d2a35394d894939458941485a2056184e184d183e483918321831282a2826881e48120b4f1b4bc3470b430a4fb24b2a470a431a3f6a3b2a371a33094f594b39470943193fa13b39371933392f292b29279123084f484b70470843183f483b10371833782f282b28274823881f381b38174813001f 14 16383 6 63 11 2047 16 65535
def f_35 : Nat → Nat × Nat := unpackForestF 0x342e8b47149624ec491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 14 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 14 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 14 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 14 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff00ff00ff00ff0
def s_36 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_36 : Nat := 0x110053003500ff0
def ep_36 : Nat := 0x2400ac00000042000000ca00000000000000000000000000000000001100030030000000110050000500000
theorem epk_36 : ep_36 = edgePack 0xff00ff00ff00ff0 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_36 : KnownBin bds_36 := by intro b hb; simp [bds_36] at hb
theorem sub_36 : ∀ b ∈ bds_36, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp [bds_36] at hb
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_36] at hb
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05f02f81685b405a02d01680b405a02a8b540aa05502a81540a02d002801400a0050028012c59604a06501280920a9800d0001 0x3e1701e0a80e84c0702202a0d0190b80c05405c2602c110150680905c0442a0201300f0880403c0302e0161500a098048440201e006090030280292d008950964984924a2405e11c2e88c170400b41f8560f82a87a150370a41b04e0cc268641302c094158460a02284e110210841003e06c1e8340f014074098360381a81a0d0070640302e014168080780203bb3b4fd71a5e9ed1f286878ea4fc3d25e0891eed4876c23fb111dd608de8c4674114f9dca5cd651e5c2872613f8ec9dc4c4de10266fd92f77495b8849d99246c684f60825ae811d65086a983f5081da560dd150667f02f3781598409c940464181f1b80d89a05c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xcdc8c8c8c8c8c8a5a0a0a07d787878787878555050502d282828282828050000 0xf17344ca511e3c44d3c5ced33a44e4f3834d573454bd11d3c40d315cc152f44b8f2d34a9729549131c3c3cd265c955244c8cf2234 8 255 3 7 7 127 14 16383
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81702e0544a8148690520a0340270ce09c1306604a1902660c01612c0504a00a5140280500a014028002800 0x2fa2c5e450ba49970902b91e5713ca4479484f018160302cd64bda896b292b64252c249d8092ad9235a242b247d608eab11cd5238a846d4c8ca8918d02309c25c104b678170602d9e03d3806658094901198059280b2282a3504c540887c0f0901a45054880990c112101e41034 11 2047 5 31 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0140280500a0140280500a0130a604c098120a21386228400800c2180300600c01801102004008000800000 0x770b8ec151cc263904452470ae8c0f02e22854240985e110201e0a8348225d024b5389281122800bcfe169f82b3e8527c09cf6129e8233c8427807cea0e9d01b388327004c9c095bc0f0101d6d490d8911a5ae34350674b8cc9418d1c31234 11 2047 5 31 10 1023 19 524287
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83f03d0fa0f41d8ba0f40e43b0dae340680d01a0340680d01a0340680d0181300600c016105404200400000 0x60d15d184d85c9a0a92e0d25c224c1549608806053011cdfa31be2b57a55a789eca93abb26d724d6dc2f5a05ab30ad5c14ab4275604dab0995212aa02353845a30894010a7c1f4f03d9d05ce20aa7013038229903d2a07628a644944862b90a5524caf4915a912ad2054a3ca74714a8d28d1850a2c9f4413a8726d084c9bc970292d82055020a53c13028214f02ce0055300a25024 11 2047 5 31 10 1023 19 524287
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xaaa1a09290898881808072707070707054504948484140323030301410100200 0xa644b814a534a444bc3cba3cb848b64cb544b24cb144b02caf24aa44aa44a24c961ca64aa546962aa426a24ca11c 8 255 3 7 7 127 16 65535
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xab950290d20a4148290520949282504a08c518230441881102203e37c0f05d0ba0740e05b0b410b010010801 0x3f51cfe231fb295f451be49f7c13dc326b2a4cbdc2f7b05df50b9e816bcc2b79055ee0a9da14bb0277484ae808dc610b881b61835e105cea0ab80130a022df03d2a07774226d35cd96a1b05735ca86a138d32698c09334ae6615415269948f055186324003278060f371af6db5ad66adaad4b49a768b4ad068d9ed0b0d1f4ca3dce27b104e5509ae5931c925b904971c2562846c407d3e0f7101761829bb0457208704122b824 11 2047 5 31 10 1023 19 524287
def cc_36_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe6361d0702b86a2a0680986609064080a00802006114248520480e2380e0380e0380641806010402 0x8a25e89a5a8925687a528724e84a4a8424683a426fa3e4f23d8313d829352c92d8112980925421218005a7f8567c83a7c039620364f03162026710252902465024789545081478054778545e0245d0344d0544d0544d85c4c01c7883a780367782e4c0224d85c5c01c508387585c750547385c730547282c72024292385104c55044 10 1023 5 31 10 1023 20 1048575
def cc_36_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x90b20230c608c118230460882750d09a0340680d01622c0580b01602c0390700c11422044008004608010001 0x9183c910349082c900248f81c01844018148e14d8b14a94946939459305e9285a920568f0528e84e8e04d8d83e7183a8d036500328c82e3c82a8c026108228b81e8b01d6e844889288812486a5c862548592885124630240423460a3c8214c819440413c6e95c 11 2047 5 31 10 1023 20 1048575
def cc_36_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01602c05049c3382514a09031863044188108610420802f85e085c080084100010000000000000000000000 0x9f92e4f89427a2b93c1509781a2a89118c04937134551a00bc5105e6812f3500192600c132828bd4045a9da2b4e914a5869d1734d9c926c24925a048b382419b11ecd48d66829a8e1492d8a2ccc5066427b311359802d4b815a5a09d1d04d9681f4b00e652065270317d01531409a540992804c 11 2047 5 31 11 2047 21 2097151
def cc_36_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8207857807427407217207017006e16e03f83c13c03a1381361360360322320320320301300300300300018000000000 0xb0a38b0234af938af1349783451344ae1345124c123441214cb235eb1b5ab1356aeb52a1b4e8e34dada4dad2456923daca39ac23583a31ab94dab1453093daa939aa13546131a804aa7849968468e04196836a40358f81495034940448f848a683ca603450828a915aa8956a814ea794d961458b1427d93a63936a705ea585aa5056a4852a404696045a383e7483aa303654832a282e3d82aa202616022a181e8b01d 12 4095 5 31 10 1023 20 1048575
def cc_36_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c8790701e01b87706c1d43a058e3005c2b8160ac0542a81502a0540a81502a05020500000000000000000 0x1344b97c124228aa115140066b80305cbaa2f59d177026bb633599d9aae00d46fe4bb132596b12adf8946fa4937b241bd0aea48564ca2ab79151bc0a6ddc516ec0bd6f05dbb0275d4126e408570041a881d4b80d9fe05cbd022b982e5c4170060a803014b70aed9856ae42ad70155b782f5b8176da09d4904ab602347810ad607ced03ab501b2b80cad205c7d02ab40130dc08ace03d6601d 11 2047 5 31 11 2047 21 2097151
def cc_36_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0b81b23b20b0179c7807807807807427407217017006e16e03f83c13a13a0381380380361360360360078060041002 0x19e134cf9226745500624857130e192570891b4647b9c23ae011b6f88d77a2bdbc15ddd8ae6e456b702adb7155d98aa6c054b5c29dab14ad50a369450b4827da313dd00976704b5f8072bf0314200ee6c0673402a070114d92a654491368a03c4541e0ae60d17adc8bb4134dcc1a4e5cd16ba68396259ca128b70937264939224587920e44577202aa6b14dc78a4e38515202838c05ac582cdd815adc0a376046c5022dcc112e20a91f0385c01863057b162bb75155b30a954852a6028d0013e5f09962815aea0ab8904ea582562011a4a0858703e7a01d6180d9680658502e3f815610098800458301eb300ecbc0d1348a8dd044 12 4095 5 31 11 2047 21 2097151
def cc_36_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9a8a1a0a099988a8888886c68685a5851505042404040404024201918180a01 0x37e9e6e954dd2a9b25733a966d93adaa6d9d4ab68936c95cd8a59af4e35aae6b154d4ab9a85534e0c6981401a69a253342a267944 8 255 3 7 9 511 19 524287
def cc_36_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e157c5605605225205205015004e14e04e04e04e04e04644604604604414214014004004003a30b8062041040002000 0x2909c7e896bf24adf823efb91ef248d738465f615ef98ad7c855bda2a5ec14ef58a6fa8533d2295e8146f38a2f8c513c4285e1136e489af804bb3825afd03960018a20077be033de0150a008f70123b6089cc124eb09a74d163a48a1d104ce8020730940062780313ce38267181102a069da35eec9ad760d5bae6a5d534eea1a573cd1b9c685c923ed011ef3456b962adca13ed209ef284bb92253c0122df090f200f4ea07254035e2818c140b59004bb6154d78926d4553682a9c113c 12 4095 5 31 11 2047 21 2097151
def cc_36_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0188f103385c4b05412614829012020240080100200400610c01612c0504a01022004008008408410001000 0x7fc2e3fc1500807907a5e8292d41295a084a503a4e8192540a91a02484f023e68d1ec0252a0028cfc13a7dc9cb944d9a3262e512678492a0c0f4c906a2c82d7f414bf809471042f32446c4923ca4d1e4288e09246fc9a362521f5298fa1447c4a63e0511ef030f7014684a2342511a2298cf92c798a53ca519e425ccf922688a635e4b1b22b8dd154 11 2047 5 31 10 1023 21 2097151
def cc_36_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x90120240480900f95f03c1780f01e03a1740e809a12024048090120148280408610c01803006004408000800 0x8789e43a4d21c2590d8188680a006510032490ba4d84d2544891a2248b1095e880ad43e55a192a50c14e85ca6c2c4f9e22750a936694994284ba1325a4601d8480cc22054210230724c835224180a20b048e61247589a4080a203048eb14c 11 2047 5 31 10 1023 21 2097151
def cc_36_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608608605785605605605605605604e44c14824804614604414404404214013e13e03c105c040021020001000000000 0x24b25a92895a4924e9209362924584c90a0123e70c8ca4715e91056a4315690854a411468a45164013e7a44ea3f1366ac4ca3e12e84c4b48e01d8f40663c0150b00463825c8dc9423605c8d41422c134684d11d61346849322f0248b0d400324c00c5302f0448e917a3945a8d115a334528a4d3a1434d8c89360624973c916312418c08e62e2318b456a2b1568a853a1814d8a84fa291398904ca221318004b9c21228a01347b04916c116270415580f5310358945322314c 12 4095 5 31 11 2047 22 4194303
def cc_36_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01e028a500a0140280500a0140232c608c108a104017c2f807c0c1180284408610c01801102004008010001 0x9952ecbe96a694ad33a55998af4ca5766429d2114a98ca343250a6227cf693a9849b3604ca6025d2f92d2400ecbc0665d02a1b8119611c4ae8d22c2692b0389541a34491252048d1340090264b6d7a5a6b52cb56951a947cd3a1769b29a4994520baa8f65047327a3580918c9252a482931514685ca0c544da4126aab84d4c8228c20f64e073268351e418c384922526911944870a448c4f245268d7930 11 2047 5 31 10 1023 21 2097151
def cc_36_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8218208018008008008005185004e14e04a24a048146144142142040109c080061060041040021020020020020020001 0x8704e1b1128a0497a8025d9b89565f25292c92a2d2467e88e9cd2369fc55a6e1559f853a4414a9f451a201429f04f9f313a9ec4d9b91329e84ba5f12d248076790199e0054400118b04d1ba254730492720446e91400335c00c570450549b917a6045d9d8d765a3598d0d56753519d09760a259760956732519c4936702459bc57a6615d9bc53a6e1499a450a671419284ea2b1367e44a9cb1269b41747f0591941566c051640135770459a85726815c00c55003124 12 4095 5 31 11 2047 22 4194303
def cc_36_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e09459028e18838808618418408218208207e27e07e07c17c07443dc3c03c03c0382380361360341340058021001000 0x2a223ca844a2a0124a7c0a29e0246bc4e1d6134a4005003244a6c5128f02400c8d1a214c3180928f14c2844b290034a3c8f68e2359480f62f035ab8d7aad352a68d369834aaacd1aa9345aa097aa525aa8c95a9d252a7093a9a24da648fa9823d9445362e1458084b697129a58495a512141c0b69502aa500a693028a4809a91025a34090a00216c9152890446c89703c05c9e917a6545d8e8d368b349a28d1654341a209768725576893686249a1491608241a0456a801599bc55a651519bc51a7f145644175780551ac13684049a0c1147d0419a851268154 12 4095 5 31 11 2047 22 4194303
def cc_36_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa03402804a394120640461883086104208410048c1001c2304600a1140188300600c00881000100000000000 0x2bf25cae08d2bd138af04d2ba24cae0d400324c00c930aa044b0517ac045aaf915abb452ad4d3a9934dae496ab7256ad893a9c24dad88fab5239aac8caa9231ad0535e914973c516b3141ac8134e9049340116b10415680f535035abc912a4234ab0932aa24ca38092a7028a98092a4250 11 2047 5 31 11 2047 22 4194303
def cc_36_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609229208a488188051c4e14c14a14a04624604604033e13e03e03e03a23a0362341340340340058040040002000000 0x536931af4796a139a6c98ab80f53706a5104cbb1af5d2d6ae86ad71b52b25a7534d36e24bd70a52b55255a6926b648d4d241ad91b5948d5d527b7013ab7c9cdbc4e2dd26d6e135b6c9a3c44c55b09a9b0453481edb40e6d906a71831a891a55e972ac46955244b50a2544922d209168844a911e59a4a2cc2485082831812342512d76b56b356b55a75a6d36b568b4c342b412f59e96ace4ad65a52b292356a916c947d4c23d94ca6c605160625b64129b1c92b564850905b63029b1412952086c309161044 12 4095 5 31 10 1023 21 2097151
def cc_36_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4390f20621c41806f0de0bc168ad05a0b03602824e19c05f0b01602c0488809002004008006508208400800 0x2f302801a54bc8925fc152a448001a34730925e4571b125979844bc926de29159509abe04526c2e5fad76f96b581356c01aadc2d3aad6857fa5ebf52edf893acb4957da46a75215f48faf947b0412dbe0955ee4a6f62517a926bd092de0491b0242ca05d5ec2aa1e0b6ef053770252b810dd64e2ea2695fa5cae11a5ce4e2e626972838b901a57e912ba468eb134 11 2047 5 31 10 1023 21 2097151
def cc_36_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0489c8618608228208208207c37c07827807807617604784604604604033e13c13c03a13a03a00b80a0081080042002 0xc6c526fe141a2413672045c5117afd45db04d3727349c98d16e3341c7096b1a259c2895afd251c2891b19245b888faae232a205767115576853725149c90515ed1413701372304ac8812721048c8011b1f045c78110ed041c0c91301254c6c152a2238c604e3171346c44a1cc1242681531c35ec68d7709355be4d4ad734aae4d1b19256c249571624eb3c92b15246a9490b1423ebe48f60a12dc4c4a7121256e44859605d5f41551302dc440a7100252d0086b8234c340e30c03400cd700325c6e85530945ebe91770e35dba4d66be355c2cd470a25ebfc9770a24ec2492702242c00906d623aadc8db0815d7cc565d8155c1c5468714d9c05170605d3d0164d6055c141470325cc04972f11242e0120dd044 12 4095 5 31 11 2047 22 4194303
def cc_36_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05d00d00d00d00bc5bc0bc0bc0bc0bc0bc0a85a80a80a80a80a80a809459409401601401010c10c0081080080002000 0x340238cfc8d22c134cd00e32d0348708f33b128ce849333028cb009336238cd48d334138ccc4d12f03447c8f32f128cb84932d028cb00934945dd1d16b4d456d2d1574a35ed24d774834ed1cd36e323dd188eb45239d108e343236d088d741234a748c65413dcf84eb3d139cf04e339136ce04d7371348644c55d03dcc80eb31039cc00e32b036ca80d7290344780c6bf25c6c8570dd044bf8d70b834c 12 4095 6 63 11 2047 22 4194303
def cc_36_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f02aa521a03386704e0983302604c0981302601d8380684d0181300584b014114a2805000500000000000 0xd9917b6545dd6915747452d90d5b5a355d8cd3b4734dba48f762239d848d6a52319684f760139d7c4d62013158c0f75e039d740d52503100cd700335ca91172bf25cd6917b4845dd6cd7b4a35dd6cd3b5a349d34d0b4b341d6497b5825dd5c972cf259af895756252d5494754250d4c576441598d055752151d441754b0594ec15750051d38d734c35c00cd5003344ae08d340138cec4d336038cbc0d2a223ccfc4a33a124cd40a32e024 11 2047 5 31 11 2047 22 4194303
def cc_36_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x3c0f03c0f03c0f015448501308060000000000 0xd8d17b4945dd98d6b65359d6cd5b49351d6cd1b64345b049376d249db0916cb2418e85376b149da85164214150413769049da011549041d38d134c354afc972a4250a888e2b82348704e22c13447c0e12f034 10 1023 5 31 11 2047 22 4194303
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_27 (Nat.sub p 864)) (cc_36_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_36_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_36_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_36_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_36_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_36_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_36_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_36_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_36_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_36_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_36_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_36_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_36_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_36_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_36_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_36_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_36_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_36_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_36_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_36_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_36_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x368493b4245da0a4ed051768093b4045005a7ebb17b5d8bbaeb56d75a76ba8e75d46bae939d749aeba0e75d06a00b4bd41a76a0d27504bda825dd412e6a094b504a3a8250d40aeea0547500bba8051005a3e9cd73298ada635cca62ae52d7b296bb94b4eca5a6e528eb2947394a38ca51b6528d7294699fa38cfd1a6524eb2927394938ce8946744932926d94935ca49a6668e33346999938ccc9a6520eb2907394838cb0946584932c05196024ca41b6520d72906800b43c79a4e3cd171e2938f145c782563c1271e0918f046c7822e3c1100149f8835ec6c2a620d77104ad8b938c5c9a62093b1048d8823ec4094e20497100538802500525e0ad770c07186034c15a8e0a93b054938295dc14a8e0a177050a200a47c0d2e5dcd5b014b977355bb92f5fc152ee4bb7724ebb9235dc8faee47b7712abb894ddc4a2ee24d77125bcc225e2936f148b77124bb814ddc094014876cb5eba89c5d44d2d96b56cb56b909c5c84d2e407172034b65a95b297ad94a56c93ab649cdb24e2d926d6c935b649a5b20e6d906a00a3fb15ad58ad5ac569d6a144b15a6da2122d108962a5eb152d58a95acc25166124b152958a91ac547d62929b1492d8a0a6c504a00a3bb0824584112b18bd58c5aafd2e56315abc2715e134ac629574932b14b55c350ac52b5628fab14735894dac4a0d62136b108200a37abd2251ad7a8d6a55624ca35a35549328d68b46a5ea981454c0928d4b552250a352b53c8f29e2514f124a781453c0928d4a546a4ea6ca251a9368d47d46a3da3494d1a4968d05546829a341451a09a8d04b48034a391ed1c8d68d04800a33a0da4d06d168908941a5da0d2ad069268348b41849a0c2280253e784bd3c25d9e0ab4f053a7828d3c13e9e09b4f04ba780333c015004a5cd8d766c6a33625d9b128ce41126c49b362459b0a74d85266c0bb36051004a3cd45725d4ad3415c9752acba57a5d2bb2e94e974a34ba4fa5d26d2e92e97496cba0665d02a00943935af49ad6a4d6ad2aa389551a4aa0e25506926b5293524ca40924d48326a399351ac9a0e64d06a0093f8f12d47895a3c49d1e24d8f0af48a4f2452691e15a8f0ab47854a3c28d1e13e8f09b4784ba3c0331e0150049dc4f17a278b51aa5c8d52846a172350a113c5689e2944e9362748313a398bc1244e8c6272b51635089cab44e4fa272731384d89c208024de2529908a4688ca6422916112bd0895a844ab4344f21a2690d12c8680c434052112a50894e844a6c224fa1126d0892e84496c220661102a009337f12f4169320b4890582882c123f8969fc4acfe2527f1273f8929fc48d0182880c123f8909fc294fe1467f82e3fc151fc052fe02500497bbc969de4acef23e7791ebbc579f4298fa144778ad3bc559ee298f71447b80c3dc051de2a4ef14e778a6bbc531de294ef146778a2bc8529e428cf212e778a23bc509de26cef12e7780cbbc05401256ed84876c2238ad79c56b4e2b56715a93ac4d1c569ce2b4a7422c3a1141d0098e8040715a338ad09c52b4e6250714ab38a4b9c5252e283d7182638c111c50620092766925334919c1278cd2366fc9e3348d59a2bccd15d668ae3745519a2b4cd156668aab684e9b426cda126668aa362571b1258cd1526bc9c334539ac2b8d6154668a5334519a62b8d31546980c34c0519a284cd13e6689eb42531a1288cd12e6752233c4d19d2a8cd12d6680cb3405401246c7349639a2b1c96595248c725163924b1c9158e2bac7155638a4b1c5140109ec195e60caeb061598309cc184660c1f3060d98305cc182660c0f00212d756babab515d52eaea94575492be1245d520aea575752a2ba94d5d4a2aea13975092008475cc2e2cc559710b8b31555982f2cc1756609cb30465981f2cc0d96605cb30265980f2cc07401086aa35e551ad2a8d595e470af2345789c2bc4d1546a4ae13455126aa891554472aa235550a6aa851554272aa1350041fa86569432aca194e50ca6a861794c078a603450c2d286159430a4a184650c1f2860d94305ca182650c0f0020ed2c8bc9645a4f12e2789413c2b89e1504b22b2591492c49a962414dc9a2588f52c46a9614d4b0a0a584f52c26a9605a4bda82581592c07c960390041ba541311628c9404c458a2a2c179160b48b05647c1e23e0d11f0588f82447c0e22c1491609c8b04d4581f22c0d91605c8b0264580f22c074010667fa5e3fd2d1fe95910250881243fd291fe9390a4b88525442894214490ff4947fa463fd211fe4f4ff26a8194c40ca21fe4a4ff24a7f85a3fc2b0020bcdf4726fa3137ca51be518df27c6f93d37c2f1be174df0b86f85a37c2b1be154ef074778363bc171be150df0a46f84e3a82e1d4150df0946f8463902e1c8150e40587202437c211be0d8df05c6f82637c0f0020acdd08861b5e30dad1aed70d76a06b95c35ca8186d58c36a46993834c9a186d38c369461b4630da11864f4cc2b86615430c989948f0c325a6192530c2518c900c308c6182e30c1480209cc10484aa392551892a568952ac5e03c2549b1740f09526a5c0482542f16a130b50884a85a2542b15e130af0885782c2bc1212a1489509c4a84d25426154110950944a84625422948128a408c5202625422142130a10384a8422541f12a0f49505c4a8262682e1341509503c4b15425c2212c1109503a00823210af108568842ac42152210a71085288428c421422109f112530892884213a2109b10a570852a8421320040f8de4b86f25a3785e1bc2d0de1586f0a43784e1bc250de1186f0843783e1d82e0ec1506f074378361c8260e41106f064378261bc0f00206c6c490362441392f09c968666b8333501992e0cc9404e4ac272521891c0c48d04e49c2724a1722c0b91405c4982e2401392309c9084e47c2723a15c9e09c8e44e47027236139190a44f04e462272301380f09c0640102e2602c008930940b00224a0105e0082e804170410a82084c104220820f0410680105a0082b004154020a81c05c0e026070110380781c03400829004138340b81a054008268041302d0b8168540b42205a0f02d0680104a00823052170290a80104500822044170220a81104c0881e0440d0020840103e0702e0381501c0980e0440081e8040f0150b80a8540542602a110150680103a0081b01e1700f0a80784c03c220040d4020680405c0202a010130080880403c008190040b80205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 878 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 224 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_7 : treeBlockF 224 256 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_8 : treeBlockF 256 288 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_9 : treeBlockF 288 320 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_10 : treeBlockF 320 352 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_11 : treeBlockF 352 384 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_12 : treeBlockF 384 416 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_13 : treeBlockF 416 448 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_14 : treeBlockF 448 480 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_15 : treeBlockF 480 512 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_16 : treeBlockF 512 544 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_17 : treeBlockF 544 576 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_18 : treeBlockF 576 608 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_19 : treeBlockF 608 640 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_20 : treeBlockF 640 672 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_21 : treeBlockF 672 704 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_22 : treeBlockF 704 736 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_23 : treeBlockF 736 768 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_24 : treeBlockF 768 800 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_25 : treeBlockF 800 832 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_26 : treeBlockF 832 864 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_27 : treeBlockF 864 878 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nj_36_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_6 (fun _ h1 h2 => treeBlockF_at nb_36_7 h1 h2)
theorem nj_36_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_7 (fun _ h1 h2 => treeBlockF_at nb_36_8 h1 h2)
theorem nj_36_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_8 (fun _ h1 h2 => treeBlockF_at nb_36_9 h1 h2)
theorem nj_36_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_9 (fun _ h1 h2 => treeBlockF_at nb_36_10 h1 h2)
theorem nj_36_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_10 (fun _ h1 h2 => treeBlockF_at nb_36_11 h1 h2)
theorem nj_36_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_11 (fun _ h1 h2 => treeBlockF_at nb_36_12 h1 h2)
theorem nj_36_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_12 (fun _ h1 h2 => treeBlockF_at nb_36_13 h1 h2)
theorem nj_36_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_13 (fun _ h1 h2 => treeBlockF_at nb_36_14 h1 h2)
theorem nj_36_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_14 (fun _ h1 h2 => treeBlockF_at nb_36_15 h1 h2)
theorem nj_36_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_15 (fun _ h1 h2 => treeBlockF_at nb_36_16 h1 h2)
theorem nj_36_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_16 (fun _ h1 h2 => treeBlockF_at nb_36_17 h1 h2)
theorem nj_36_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_17 (fun _ h1 h2 => treeBlockF_at nb_36_18 h1 h2)
theorem nj_36_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_18 (fun _ h1 h2 => treeBlockF_at nb_36_19 h1 h2)
theorem nj_36_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_19 (fun _ h1 h2 => treeBlockF_at nb_36_20 h1 h2)
theorem nj_36_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_20 (fun _ h1 h2 => treeBlockF_at nb_36_21 h1 h2)
theorem nj_36_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_21 (fun _ h1 h2 => treeBlockF_at nb_36_22 h1 h2)
theorem nj_36_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_22 (fun _ h1 h2 => treeBlockF_at nb_36_23 h1 h2)
theorem nj_36_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_23 (fun _ h1 h2 => treeBlockF_at nb_36_24 h1 h2)
theorem nj_36_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_24 (fun _ h1 h2 => treeBlockF_at nb_36_25 h1 h2)
theorem nj_36_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_25 (fun _ h1 h2 => treeBlockF_at nb_36_26 h1 h2)
theorem nj_36_27 : ∀ i, 0 ≤ i → i < 878 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_26 (fun _ h1 h2 => treeBlockF_at nb_36_27 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 878 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 878 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_27
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xf0ff0f00f0ff0f0
def s_37 : List Nat := [0x505505005055050, 0x303303003033030, 0xf0f00000f0f0, 0xf00f0000f00f0, 0xf0ff0f0]
def g_37 : Nat := 0x1071030030f10f0
def ep_37 : Nat := 0x20800c0000000000000000000060020000c00e0000000000000000001021030030010000104100000001000
theorem epk_37 : ep_37 = edgePack 0xf0ff0f00f0ff0f0 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_8, s_8, 4, g_8), (m_3, s_3, 4, g_3)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_8
  · exact lb_3
theorem sub_37 : ∀ b ∈ bds_37, 0xf0ff0f00f0ff0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf82fc03e01dc5ee0750ba81cc2b2d5902c81640b205512a814c2a6053029814c09c2cd065851c48e0470228514086129680d0001 0x2045802c501f14c009400b04c02a5c1d254009281c124060240295c1a05c0b1341803402a5e2425a2325602a522224e2124a1e2461b24201a3e01a3d0192d0092901925009210185a190561704e018420183a01839020360183102026018250181a018161435c133501215c0095000938101340d45802c500c14c009400b04c060240093c0303c0183a050360302e01822062400502c0093c0303c02b5e1535a1135602b520f34e0e34a0a3460934201a3e01a3d0813e0193d0713c00939019350193200931009300184a040460203e0183d0202e01829018220182102b4fde34bd634702b4302a4fce24bc424702a43be23fb123b922376b2330294f0094b02947009436713f0093b62137009335912f0092b4d127009230284f0184b41047018433703f0183b26037018331602f0182b01027018230081f0181b01817008130001f 13 8191 6 63 11 2047 20 1048575
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a61a41a21a019c29445dc5c05c05c05c05445405405404864804614604604034003c205c040002000000000000000 0x6d10184006930b04c029328024060aa80266007818120ad7bf35af8d582b5206d381b4df4937c2453c8f7b239e88d5b231064f4193a024e40938e44d81935e04d009310612818499c11818419c0d818355c0b81822d49734250cc57009500a9730254069100928bc490602406d002b50ac942a05c0293280240b17b645ac91582c5206d381b4dc4936124928916e241b48f6c2350653409490651409410616a90569c138184d9c0f81839060c81831060a84026060681816024a25124 12 4095 5 31 11 2047 18 262143
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x820e0808201f457c0589a6201880620188062017455d016835a016415804f9a3d04ec23908e013608d80330cc813200c8026300a40200002 0x5f458058a154530152e5d254a0248060a2e01255134054bc0a968152b02a52c249d8092af1235b2420147c028f404ad02956b429c02508049d009399c26c024c67093009250305a060a40c12818210303202046b22c02c50aa299501300c2050124030514809281200093c056bc0ad6815ab02b52b069d5cd2a99a3513420147c028f414af00952012953c51a709f0093d9c25c024a40491009210307a060e40c1a818310103a060540e2a2b0440506806d7220ae028448e6a8069500e28472408629802d7005a681b45884920a90414a6c3145010740a0d80c152a0263403c060480e2f01c5d986bafcd6591aacb351946920ad06492ea4259224ab209441526c62458a2bc0657610ae00959032aa0654804a8809500129202504142f0185d0509c061240c210184103074a40d8c817018220103c02048049c40134 14 16383 6 63 11 2047 19 524287
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xda2ed03681a05d006803401a00d0063171818c0c606302e8d740ba05d02d84ee07603b01c0679a3c01e00d8668100d0000000000 0x2a5c7f2545012401828720247d15c7c1540092c76018710147825c772540192876124060247415c731546e14c0192c72018710146e23d6d2358334d8034a903468e34502a5e8d25d02a5c8925a88256872558525402a528424e8324d8223e8023d5b12d7e12a00929009287b1267a12579124009211b02d7502a0182901828700266f0256c024018215514c6904c0184002b5e02b5a02b5602b5200b4e00b4d5823d6a239682355b2310295e009520094a00949631460094163136009355a12e009220183d0183901835018310081d0181502a5c652545012400a4c02c5e02c5a02c5602c5200b4e00b4d6624d6024953245642410095a029566314e0094d6313e0093900932009310092a4f1260184d0184901845018410181900811 13 8191 6 63 11 2047 20 1048575
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x902c80240120090043161810c08604302180f853521a00c046002c111148804402200c146001860c004082000820400200004000 0x9f45802c505514c9a04c018409d4589c45001b4c9b04c9a04096458954509414c019400b04c02c5eb045aaf459ae458ab45602c52a945102c50a534e8234da825aa7256a624e8424da623ea5239902328e231a214ea114da014c00949531459e14200941009409904e9804d9704c018490a0459304201841018403c03d2c035862549124c8f24c6d0248c254029287d12478028740248c254009288b124018288a02402a5c8123c7f1287c12477028730248123a8623600a446e0248125400a34 13 8191 6 63 11 2047 20 1048575
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8368018007e17c17c07827806c66066006005c23163002652602602601c51c01251010e10c10a10a00a0005000000000 0x2b5ec335ac135602b52b534e8334dbb24aba249a624683241a6236b62355813d00939c0135009313d04d2d0450f03d01839bf0350183102a34912348f24400928b9124aa45802c505514c009400b04c0184002a5c8c25400928501240182806024b312c00920bd35abc356bb34eba34da53458034202a5eb825ab725602a52b6246a5245b523e8023d6012d00929b4125009212102d01829b20250182102b5ca415c9f1509d05c96050aa45cad15c00950ac05c01850aa35ca315c029509c05c9505002c5002b5000a4c00a4ca4458a345000b4c9b04c94040 12 4095 5 31 11 2047 20 1048575
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe3ade2de0dc1d82d80d04d009da98296194190290088488051c5005005004464404024003c23c005c040040002000000 0x2c5e02c5ddd45502c5202b56dd35502b4e02b4dd525902a51c323de3239e0235892310295d029550293d0093902935009310285d4a0553f03d01839df0350183100b5cd915c8c25400c5cd935cd923902a310293dc9135dd45e02c5d02b5e02b5d02b4edd34902b4202b41dc25db8259ab255db25102a4dc8245da15e0295dd815c0095902955029520095100950d705d018593205501851aa244d112402a38aa458c71540092cd134902b4102a4dc7245d545902c5102b5e02b5dc635502b52bd34aa834602a56c6255d424eb824ad32468924202a3e02a3d0292d0292a0092900928d212602925d0124009212402d01829cf025018218c35402a3400938cc13401838cb0348c450c915c00a5cc7124c645e02c5dcd35dc3359ab355ca35102b4dc834502a5e02a5d02a4ec624902a4202a41bc23aa72360295d0095902955009510294d02945c505d0185911055018510284d46045c215c00950 12 4095 5 31 11 2047 20 1048575
def cc_37_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x28a28140 0x55358e2278014c3841e00c30 6 63 3 7 10 1023 19 524287
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_7 (Nat.sub p 224)) (cc_37_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_37_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_37_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_37_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0xdf473c24f3841e6fa35df06a02d2f5da4eba5dd74a3ae57b651ceb95cd70ba02d1f3e2ce7a4ecf48d9e49b45a4e7924cf04a0292f15aee5934cb0698ad4724ae62b45c72498a927142e80a47bf6b584572fdab5f935bf06a028fec9ad59356b269d64d36e4925925ab24ad6491ac91f59125b325964094051dc9c5a938b327162b0ae5605c938ad54d724e28c9a5a934ad268fa4d1cd1c58a38a12653a4ca6c994c9f8b12650a6a2c4d4509a099341024c274984d930992916252284a14c93084028de4526363468f498d8d15b12ec52548a24914091b12d362566c4ab0c8d9b12a3624e6c49ad88fa052a3623d7f4a8d84a9f0ae3e1546c24cd8495b0923b25c764a8ec491b0153895c712a8e2061c40a360266c04ada8f5b51ab602401466d08e5a426342350127ec6935952a31a416327c024dd69272d24a5f8b0b4919712a2e0245a484b45380497a734e4e694a916150a62a04c4e68ca409139a1282404e28c9c4b80493a135d426a284d25092ea1251474808491508af21a494328a845700423a0134386b470d58e1269c24538472708d4e09b1c1340107e4f168cd2e19a50332b84f1589d2697a542f2484e9049d1e93a352a4a0541709c2b140242707c020dc94920ba5a174ac2e9385d250fc581f2982e918712a0e12417484341705c2b0c0341709c020bc09ad0935c126a02457009ab081340269c04d282e2c0594c0b09804d1809a10113e022780a90014160104603078040b804138001f 8 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 228 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 96 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 96 128 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_4 : treeBlockF 128 160 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_5 : treeBlockF 160 192 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_6 : treeBlockF 192 224 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_7 : treeBlockF 224 228 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nj_37_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_3 (fun _ h1 h2 => treeBlockF_at nb_37_4 h1 h2)
theorem nj_37_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_4 (fun _ h1 h2 => treeBlockF_at nb_37_5 h1 h2)
theorem nj_37_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_5 (fun _ h1 h2 => treeBlockF_at nb_37_6 h1 h2)
theorem nj_37_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_6 (fun _ h1 h2 => treeBlockF_at nb_37_7 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 228 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := nj_37_7
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xf0f0f0ff0f0f0f0
def s_38 : List Nat := [0x505050550505050, 0x303030330303030, 0xf0f0f0f0, 0xf000f00f000f0, 0xf0f0000f0f0]
def g_38 : Nat := 0x107050f105010f0
def ep_38 : Nat := 0x408000000a00006000a004000e0000000000000000001020000100010000104050010501000
theorem epk_38 : ep_38 = edgePack 0xf0f0f0ff0f0f0f0 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 5, g_25), (m_8, s_8, 4, g_8), (m_6, s_6, 4, g_6)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_25
  · exact lb_8
  · exact lb_6
theorem sub_38 : ∀ b ∈ bds_38, 0xf0f0f0ff0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xab02ac0a80e39a8e023808b0e2817069c007001c006d0db406d01a05670535a4d013404d013404d01205480114345011014304a5a01a0001 0x1d15c019500805c00c5e00c5d02b4d02b4902b4502b410c24d1e2491c2450f2410194d0194901945019410085a00859170560085117046008450283e008320e02e008220081a0181602a4c192440402400b5c00c5e00c5d02b5d02b5902b5502b511a25d1425907255182510195d0195901955019511705e0085d1704e0084900842008410083a028360082a030260181e008121335c02b500805c02a4c11244019281012404024081441525e1425a122560f25202a4e02a4a02a4602a4200a3e00a3d0192d0192901925019210e05e008520084a028460083a00839020360083102026008250181e008120a35c02b500915c019500805c019280612404024042500093c0c35e0b35a073560535202b4e02b4a02b4602b4200a3e00a3d0193d0193901935019310085a030560284e008420203e0083d0202e0082900822008210081a01816de34f02b4bd634702b43d124fc824baf2478c24302a3f7d23b6b23702a336314f0194b59147019430293f0193b44137019333412f0192b1f127019231b04f0084b16047008430283f0083b02837008330d02f0082b01027008230181f0081b01817008130001f 14 16383 6 63 11 2047 20 1048575
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0aa0a05a009c29c09c098298094261a6005c25c05c05c05c05255015005005005004844804424023c23c03c034401a 0x2a4c7c4889849004143d02401050ec09178a23804405298d8132192f4225a7e4acf094815273a24a7248c0a9080d1f01a3d6e2bc065480ca53514603274064e5209b019314824c064940c16808290304a020840c0e8181501090cc11181ae02b505e2b8b8170042826124548b0a51414026008404c4a0880b0049e2103c01478840f00c25220464203c0604991af3135a5a6acb0d4815a72b34a4e68c0ad080d1f01a3d032b494559209f0193d4825c064a40c91019214607c060f5001e008390306a060c8041880830 12 4095 5 31 11 2047 19 524287
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd236903403a00cc14a725012028e0c7023811c08624109f84f817813c01c86e406c1b505a80d406a029302c81400a00500280005 0x69501526602444c248020a2f81201c50016b96c0d00e2f01c5dc46ba0ad6691aa82b51c24bb08965692ade251ba49b70916d0af0195db429c065240ca10194103275284d80c9525126030ba021640c2a808510303a060540424580440368954972a1285305c010a12c550149a01b48900780a4d269a201a4403681348c2381e02b5096681180f005a64824e05484028e80d1b0292d8e24a0612a30230083a0506cd80780c095745eac8b54915a8a295035e056a406d380da6cf24d744929c916712082a3d9846a0656a50ab0294e0329a0a4f80c9c8193203262d44b80c914904e0309b14130042481845030840210404200083901062020640408c135c056a0bc572002e00850 13 8191 6 63 11 2047 19 524287
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc4a5ca40a40a40a40a409a59a09a08e68e08e08a28a08818808428404dc4c04a148146144140238401c000000000000 0x7f34e02b4202a3d6e2358b45e02c528a35a8935602b4e02b4d6d34502b428825e8625a852568225202a466d24502a3e02a3d3a12d0192981125019210282d0282a008290082880026028257e024008217a35c7915c019507805c008507334402a3401938761340083875034733507205c02b5000a4c6e0247c45e7b45a774567445202b5a713566d34e02b4d7025a6f25602a4e02a4d02a3e6d23902a3202a316c14d0194927145019410293d4c1350284d0084902845008410283d0283501c540195001a5c2f15c00b4c5b0340184a5b0463801e0181201c5e01c5d5734d02b496a34502b416925d682553224d67249662453c2410195a019595a156019515a146019453712e019220184d0184a008490084865046018456404400841 12 4095 5 31 11 2047 20 1048575
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x822c102080ec67603b01d80e427203901a0ad006803401a00bc55e02f007c03421808b0450228010107043801c00428200004000 0x281264fa4426248030a244124c95c9d2993851006964a818900293293661228164c96488034a254920202493299245100296488189002952d7685ad56b56ab6ab5497aa52e8164ea849a05932092553a46a648b489100b2151a3ea147a784b6789500d2901a513649a6892cb92401a421e0b6501500429008511e09a3812c682400842f4911fc120163402ea0059200214438247a6b8e69100694421240085106091b8a20052c 13 8191 6 63 10 1023 19 524287
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9004802401200862c3021810c08603e15f00f807c03e01c8a5642a013089804422200f0850a28008304001040800400008000000 0xbc35cbb3502f15cb605c0185000c5cb925cb8250b705cb6050b235c02b50b115c019500805cc245ea345dc735ec635dc535c02b5977355c435202b5102b50c325eaa25dc324ec2249ad242ab2418923a6f236bf15ebe15dbd15c019592d155ba15201951019506814d5c145b505eb405db305c0085907055b00520085100850ae25ca5234ac25c9812400a549912473244a01289d124028289302402a4ca223c9f1289c1249602892024a224aa5246a224400a34 13 8191 6 63 11 2047 20 1048575
def cc_38_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5ae02e00de1de0da2da0d249fa9e09a29a09a06f66c16a15e65e05265204e24e02361851801800e50c10a10a00a0005 0x2c5e02c5d02b5a02b59dd35602b51dd34602b457c24de3249e0245822418b23902a315714d01949df145019410293d501350284d0084902845008410283d0283500b5cd805c7324400c5cd825cd823e02a320292d7212502c5e02c5ddd35e02b5ddd34e02b4902b4202b41dc25d8625977255db25102a3d71235da15d019595215501951d905e0285dd705c0085902855028520085100850d505c00850cc45ea945d7c34d02b49d434502b41d025acf259c3256a9251c3246ce2456915d5d1553214d01949d3145019410c04d00849d204500841ae244ac2547a35c02b502f15c019500805c0085002a4c7324401928261240082804024cb02c00820d035ecf35dc2355a13528a34a70346ce256c225502a4e8624acd24602a42cc23ea123d4212d01929ca125019211402d00829c90250082102b5cc115cbc150b905cb20507a35cc015cbb150b805c0285000b5c00a5c01c5cc125cc0250b705cb1050 12 4095 5 31 11 2047 20 1048575
def cc_38_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x28a28140 0x3d34ce229803503842600440 6 63 3 7 10 1023 19 524287
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_7 (Nat.sub p 224)) (cc_38_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_38_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0xdf493c253384266fa45df28a02d3f5da76ba5dd74a3ae5775c2f6c23ed70b802d1f542e69345d228ba41140527e4b5ec96bb9295b252364a3ecb05992497241280a4bb06bd60d76c1ae58352b049d60927012e60250b02bd60576c0ae5db5cbb6a16054ad92e5b250b60b96c142c02f5805db00b962d72c4ae580520148f5c97235ab5625c8d6ab1a97a352ec6a4d8d48d1a916952346a448d47d44912351ecfa4c9f4891a4aa70a64e1448d24d1a4966126cc2458d2492a91254924682a9029920512400c480148d04d1a096341200a437e8bcfcd69f9ab3f25e87048fc969f92b4192483048fc949f892bf0267f69cfc090051db645e6c8b4f0d71e0ae3c05c6c8acea4d1d41a36452726a0e4171b1ab3625a6c4acdc091b11cb614d0146ec8d15912eb225564492c89159023320440129eb4d75692eafa445f048b49456926ad2455b068b453804a3ac044458bc8b1694d2e29a50530b88b159162922b5e4549a8a905351822a354b6808a55914272324e4624a8c119142600937354bc6a96901ae2005c354ac7a910f4121aa523b0486a928d5231c044352bc6c130d4a30092f3308840d7881ad1735c2e2b85c17081ab103522069451160a2281404c2068c4c94080ab1012e2007c42118840f1003c0124e3892474ae0e2450109e2e97465220ba511709c0211c392f0725a136b81c9584122081240e4a41c17804178135e026b410d7020ae0405c026ac0c49009a902250020ac040b804138001f 8 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 228 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 192 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_6 : treeBlockF 192 224 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_7 : treeBlockF 224 228 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nj_38_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_5 (fun _ h1 h2 => treeBlockF_at nb_38_6 h1 h2)
theorem nj_38_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_6 (fun _ h1 h2 => treeBlockF_at nb_38_7 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 228 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := nj_38_7
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xffff0000ffff00
def s_39 : List Nat := [0x55550000555500, 0x33330000333300, 0xf0f00000f0f00, 0xff000000ff00, 0xffff00]
def g_39 : Nat := 0x171500005f1f00
def ep_39 : Nat := 0x480a000000000000000000000000000000000000060400000a0e0000121000000010000014150000501000
theorem epk_39 : ep_39 = edgePack 0xffff0000ffff00 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 5, g_20), (m_9, s_9, 4, g_9), (m_4, s_4, 4, g_4)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_20
  · exact lb_9
  · exact lb_4
theorem sub_39 : ∀ b ∈ bds_39, 0xffff0000ffff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf22f903b85dc0ee0750ba81cc2b2d5902b855c0ae05702b81485a20d102881440a204d125851c48e0470228514086129680d0001 0x2a4c20244009281f12406024009281d124101441a0440294c1804c2525e2425a212561e25202a4e1c24a1b24602a4201a3e01a3d0192d0092901925009211905e018520184a170460183a01839020360183102026018250181a0181600948151441235c02b501115c009501005c060240c4580b4500a14c009400093c0303c0184a050460302e01822062500502c0093c0303c1435e1335a0f3560e35202b4e0d34a0934602b4201a3e01a3d0813e0193d0713c00939019350193200931009300185a040560203e0183d0202e018290182201821de34f02b4bd634702b43d124fc824baf2478c24302a3f7d23b6b23702a336714f0094b62147009430293f0093b02937009335912f0092b4d127009234504f0184b3b047018430283f0183b26037018331602f0182b01027018230081f0181b01817008130001f 13 8191 6 63 11 2047 20 1048575
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00e80330529c940480a3831c08e047021890427e13e05e04f00721b805c00e005862c01600a430b205002801400a00014000000 0x1c50016b8f40d00e2f01c5d886ba0ad65a1aa82b51864ba90964792ac02517e49af89140cae80959032aa02545e02f0185d7809c061240c2101841030749c0d80c1504026030340605804a43a14403688dc971b1283515c012a0a4150141a01b48582780a0d179a201a4403680bc8c1589e00a4c5869c0ad08051e81a350527aac4d40c2528046010540a098c00f01812056a0a4d01401e3945e708b4d11599a293235e056a406d380da6b124d3849224915812082a3d5c46ab45380ca6aa14c01292065140ca10094101280024e404988185a4e0ac0a1380c268283e03072060c80c189702e030440207804092335c056a08857004a81005c 13 8191 6 63 11 2047 19 524287
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe03e00e00d65d41a1aa00a00a00a00a009659609039008e18c159a5805615415215014c24440dc0c00c00c00c0006000 0x17cd7015a85515c0549974912809201828b804954513092f6025abc4ad6c948152702a4a0548c0a908051f00a3db42bc0254804a50294601274024e6709b009319c24c024940c16818290304a060840c0c80811ac6b80ad42a8ae5405c030a1404900c1452024a04a0024f2c1af5735aa66ad44d4815a702b4a0568c0ad08051f00a3d012b53c55814a7009429c27c024f670970092901244024840c1e818390306a060c4040e81815038a8061400d2e1005c016b8f40d00c1d3d0363403c060480e2f01c5d7269a0ad2661a282b41964bb28954a126c92499048a789040ca68194a012920252238a3019458c288025040c2d01859780ac06145e023018453205c060880d2a02a4c84488024a2089206024 12 4095 5 31 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x83033f19c0ce067033819c0c45620310170cb805c02d09680b215902b895c077c3b01d80e063da1e00f006c634100d0000000000 0x8b45e02c528a35a8935602b4e02b4d6d34502b428825e8625a852568225202a466d24502a3e02a3d0292d0292a009290092881126029257f124009211c02d018297e025018217a35c7915c009507805c018507334402a3400938761340183875034733507215c02b5000a4c6e1247c45e7b45a774567445202b5a713566d34e02b4d7025a6f25602a4e02a4d02a3e6d23902a3202a310294d0094902945009410293d029356c04d0184909045018410283d2e0355515c6905c0185000c5e00c5d02b4d02b4902b4502b415824d6a249682455b2410095a00959631560095163146009450293e009325a12e009220184d0184901845018410081d0181502a4c652445012400b5c00c5e00c5d02b5d02b5902b5502b516625d6025953255642516315e0095d6314e0094900942009410093a029360092a4f1260185d0185901855018510181900811 13 8191 5 31 11 2047 20 1048575
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0450200b0008004002001000762bb01d80ec07603519a80d406a033089c04422008f047023801810b045802c00c28408200004 0x4f14c9d288014b25c0c49014994993091006944b924060491e57254a64a14401a5926062480a47a4d8e48b52d7685ad56b56ab6ab5497aa52e8164ea849a05932092553a46a648b489100b2151a3ea147ab64b67c950052900a513849a6c92cd12400a423c0b6581500c29018512209a4012c682401842f491200920163402ea0059200294439247a6b8e69100294421240185106091b8a20052c8069c05d080b1eb7235 13 8191 6 63 10 1023 19 524287
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04d026812059004802401200862c3021810c08604301f0a6a43401808c005822c0140878a3c012309003841c00e00508280005 0xbc35c02b505515cb705c0185001c5cba25cb9250b805cb7050b335cb2350b115c019501005cc245ea345dc735ec635dc535c02b5977355c435202b5102b50c325eaa25dc324ec2249ad242ab2418923a6f236bf15ebe15dbd15c0095953155bb1520095100950b605eb505db405c018590f055b005201851018504a04d3e045ae25ca5234ac25c8e02400a548f02473244029289e124990289502402a4ca223ca01289d1249802894024a224aa5246a224400a3402a4ca0244501240182893024 13 8191 6 63 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5ae02e00de1da2da0d24d209fa9e09a29a09a06f66c16a15e65e05265205204e22361851801800e50c10a10a00a0005 0x2c5e02c5d02b5a02b59dd35602b51dd34602b457c24de3249e0245822418b23902a310294d0094902945009410293d029353904d01849df045018410283d3203500b5cd915c7324400c5cd925cd923e02a320292d7212502c5e02c5ddd35e02b5ddd34e02b4902b4202b41dc25d8625977255db25102a3d71235da15e0295dd815c0095902955029520095100950d705d018593405501851d515c00950cc45ea945d7c34d02b49d434502b41d025acf259c3256a9251c3246ce2455814d00949d3145009414b05d3f0551404d01849d204501841ae244ac2547a35c02b505515c009501005c0185002a4c7324400928501240182806024ca12c00920d035ecf35dc2355a13528a34a70346ce256c225502a4e8624acd24602a42cc23ea123d6012d00929cb125009212402d01829c90250182102b5cc115cbc150ba05cb30507a35cc015c02950b905cb205000b5c00a5c00c5cc125cc0250b805cb1050 12 4095 5 31 11 2047 20 1048575
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x28a28140 0x3d34ce229801503842600c40 6 63 3 7 10 1023 19 524287
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_7 (Nat.sub p 224)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xdf493c253384266fa45df08a02d3f5da76ba5dd74a3ae57b651f6b95cd70ba02d1f54ae69345d228ba41140527e4b5ec96bb9295b252364a3ec924b944b3241280a4bb06bd60d76c1ae58352b049d60927012e60250b02bd60576c0ae5e35cb02a56e972dd285b85cb70a16017ac02ed805cb16b962d42c4ae580520148f5c97235ab5625c8d6ab1a97a352ec6a4d8d48d1a916952346a448d47d44912351ed02448d2553a53274a2469268d24b1a4925d264ba44972491a0aa48a64914492031240523413468258e49b1c916341200a437e8bcfcd69f9ab3f25e87248fc969f92b4192483048fc949f8934034e7e248fc094051db645e6c8b4f0d71e0ae3c05c6c8acea4d1d41a36452726a0e4571b1ab3625a6c4acdc491b11cb604d0146ed0925a42e342450129ec6975952231a516329c0251d692f2d25a5f6b8b495971222e0245a4a4b45780497a735e4e6b4a8d7150ae2a05c4e6aca409139a9282504e2ac9c4b80493a3345464ba8c9551924a32454628c8c51004279e35d3c4ba8291104921e2513c49a78914f41a1e04e0108e745109e2f13c5a354b86a940d4ae13c56278a44ed789d2693a412f4604e8d49ca715b4e2b26a4e530a1a01403c270ac020dc5d2f0ba5a226b8445705d2b0fa441f2482e94874920ba4a1748c341105c2f0c04c1708c020bc54a20135e026b420d7040ae0805c026ac04d4809a5054580a8a01453009a30113e022780a94014160105603078040b804138001f 8 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 228 bds_39 (dagTraceF m_39 s_39 7 f_39) (cur_39 0) s_39 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 228 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 228 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := nj_39_7
theorem lb_39 : LowerBin m_39 s_39 g_39 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xff00ffff00ff00
def s_40 : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def g_40 : Nat := 0x17003f13001f00
def ep_40 : Nat := 0x2800000c0000000000000000000006000c02000e0000120030130010000014000010001000
theorem epk_40 : ep_40 = edgePack 0xff00ffff00ff00 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 5, g_26), (m_9, s_9, 4, g_9), (m_7, s_7, 4, g_7)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_26
  · exact lb_9
  · exact lb_7
theorem sub_40 : ∀ b ∈ bds_40, 0xff00ffff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xab02ac0a80e39a8e023808b0e2817069c007001c006d0db406d01a05670535a4d013404d013404d01205480114345011014304a5a01a0001 0x1d14c019400804c02b5e02b5a02b5602b5200b4e00b4d0c23d1e2391c2350f2310193d0193901935019310285e008520084a00849170460084117036008350e02e008220081a0181602a5c192540402400a4c02c5e02c5a02c5602c5200b4e00b4d1a24d1424907245182410194d0194901945019410085a028561704e0084d1703e0083900832008310082a030260181e008121345802c500804c02a5c112540192810124040240813402a5e02a5a02a5602a521524e1424a122460f24200a3e00a3d0192d0192901925019210085a028560e04e008420083a00839020360083102026008250181e008120a45802c500914c019400804c019280612404024042400093c02b5e02b5a02b5602b520c34e0b34a073460534200a3e00a3d0193d0193901935019310285e008520084a030460203e0083d0202e0082900822008210081a0181602b4fde34bd634702b4302a4fce24bc424702a43be23fb123b922376b2330294f0194b5f147019435513f0193b44137019333412f0192b1f127019230284f0084b02847008431b03f0083b16037008330d02f0082b01027008230181f0081b01817008130001f 14 16383 6 63 11 2047 20 1048575
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00b00a65a60a609c59c098298094261a6006006006005845805425405405405404a54814804424023c23c03c034401a 0x7c8b00b14150a63d04c010800a971d92a2612401050e809014ae3805c54268d80d0152f4225a824ac0a94a01273f24a7848ce49080d1f01a3d032b4dc559a8a70194203274064e5209b019314824c064940c16808290304a020840c0e81815646b8c4d41802e0085001070b80d15a2c02c5054298a41300420261244c480880b0049e2103c01478840f00c1d220364203c0604815af3335a5e6ac0ad4969a72c34a5068c9cd080d1f01a3d0329494519209f0193d4825c064a40c91019214607c060f5001e008390306a060c8041880830 12 4095 5 31 11 2047 19 524287
def cc_40_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0a82a80a61a41a21a019c29445dc5c05c05c05c05445405405404864804614604604034003c205c040002000000000 0x41c5e03403688065000d262a14c01479180900c1d460366c03c0604815af5d35ab86ac0ad480da701b4db649b68915691ed9239b046ae48c40ca5019498a28c06506289b019356a25c064880c1e8183a01072020e2b81b01835ac068020c6992e52250a20b802140152e4e254034889849004144d024036800ad4249284805c0149918090162f5445aa08ac0b1480da701b4d9e49afc9254122cc2419647b288d40cad471568a29c06536289f0193903264064c40c95251260309a021240c22808410303a06054041443024 12 4095 5 31 11 2047 19 524287
def cc_40_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe606e17701b80d036803401a00cc16603301845c206103081840b82dc02e00f20760b909b84d816813401886c016003001218024 0x7f25c7e2542612401828700247c15c7b1547814c0192c740186f0147823d7723502a5c752540192874124040247215c711540092c700186f0148334d8034a903468e34502a5e8d25d02a5c8925a88256872558525402a528424e8324d8223e8023d3912d7d12a01929019287a1267912576124019210f02d7302a00829008286e0266d0256c0240082101c54491440293401b5c6205c029446535401a5401c50652406104c00c5c00b4a01b466223902a310293d611350084a028460182a480263801e0181201c5e01c5d6a35d5d35950355693516834902b416725d422592f2556625102a4d642450295e0195d0294e0194901942019410193a471363712e019226305e0185d6005c008590185501852008510085000849008410081900811 13 8191 6 63 11 2047 20 1048575
def cc_40_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04816401200900480218b0c08604302180f853521a00c046002c111148804402200c146001860c004082000820400200004000 0x9f4589e4502a14c9904c018409c4589b45000b4c9a04c990409545802c509414c019400804c02c5eb045aaf459ae458ab45602c52a945102c50a534e8234da825aa7256a624e8424da623ea5239902328e231a214ea114da014c01949281459d14201941019405a13d4a1359804e9704d9604c0084907045930420084100840862549124c8f24c771248c2547f1287c12402828720248c254019288b124008288a02402a5c8123c7e1287b12475028710248123a8623600a44781248125400a34 13 8191 6 63 11 2047 20 1048575
def cc_40_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8368018007e17c17c07827806c66066005c25c03163002652602602601c51c01251010e10c10a10a00a0005000000000 0x2b5ec335ac135602b52b534e8334dbb24aba249a624683241a6236b62355b14d4b1452d13d01939c0135019310c03d00839bf0350083102a34912348f24400828b9024aa45802c502a14c019400804c0084002a5c8c25401928261240082804024b402c00820bd35abc356bb34eba34da53458034202a5eb825ab725602a52b6246a5245b523e8023d3f12d01929b3125019211402d00829b20250082102b5ca415c9f1509c05c95050aa45cad15c01950ac05c00850aa35ca315c9e1509b05c0285002c5002b5000a4c00a4ca4458a345001b4c9a04c94040 12 4095 5 31 11 2047 20 1048575
def cc_40_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe3ade2de0dc1dc0d82d80d049da98296194194090290088451c5005005004464404024003c23c005c040040002000000 0x2c5e02c5ddd45502c5202b56dd35502b4e02b4dd525902a51c323de3239e0235892310295d681555d13d01939df135019310285d028550283d00839028350083100b5cd805c8c25400c5cd835cd823902a310293dc9135dd45e02c5d02b5e02b5d02b4edd34902b4202b41dc25db8259ab255db25102a4dc8245da15d019595015501951d905e0285dd705c0085902855028520085100850aa244d002402a38aa458c71540092cd034902b4102a4dc7245d545902c5102b5e02b5dc635502b52bd34aa834602a56c6255d424eb824ad32468924202a3e02a3d4212d01929d2125019210282d0282a0082900828d102602825cf024008218c35402a3401938cc13400838cb0348c450c905c00a5cc7024c645e02c5dcd35dc3359ab355ca35102b4dc834502a5e02a5d02a4ec624902a4202a41bc23aa7236c515d019592f155019510294d641450285d0085902855008510284d02845c205c00850 12 4095 5 31 11 2047 20 1048575
def cc_40_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x28a28140 0x55358e2278034c3841e00430 6 63 3 7 10 1023 19 524287
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_40_7 (Nat.sub p 224)) (cc_40_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_40_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_40_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_40_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_40_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_40_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0xdf473c24f3841e6fa35df26a02d2f5da4eba5dd74a3ae5775c2f6c239d70b802d1f3e2ce7a4ecf48d9e4973c1368349cf0480292f15aee5934cb0698ad47242e62b45c70498a92714ae80a47bf6b584172fdab5f935bf06a028fec9ad59356b269d64d36e4125925ab24ad6491ac91f5a02cb224b64094051dc9c5a938b327162b0ae5605c938ad54d724e28c9a5a934ad268fa4d1cd1c58a38a12653a4ca6c994c9e8b13d1424ca14cc58998a13213264204984e9309b26132522c4a14c93084028de4526363468f498d8d15b12ec52548a24914091b12d362566c4ab0c8d9b12a3624e6c49ad88fa052a3623d7e4b8fc951b0953d95c7b2a8d8499b092bba3d7746ad8491d12a3a1246c054de571bcaa378186f028d8099b012b602401466c0d7581a8b0349604bac0945952030245600bcc28e5849ab005c0128ebc0d159ad2b3565649aac915591cab2355606cac0d0049fa2c5a514b8a2941442e22c564549a9a951341222a414547a8a8d521282405c452ac8c091149f00937430486a968d52b1aa4e354947b160f4261aa463a4a874090d5211c05c352ac6c0d0d4a70092f206b460d70c1a81805c206ac5c0d081a71034a298b052530a42610346206844c90080a31012e2007c420d8840f1003c0124e388e474a60e2350107e2e934652a0ba411707c020dc39270724a138b01c918412a081240e4841c13804178134e026941116020a60404c0268c0c49009a1022400208c040b804138001f 8 11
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

def m_41 : Nat := 0xffffffff0000
def s_41 : List Nat := [0x555555550000, 0x333333330000, 0xf0f0f0f0000, 0xff00ff0000, 0xffff0000]
def g_41 : Nat := 0x153f135f0000
def ep_41 : Nat := 0x2a004c00000000040c020a000000001030130000000000150010500000
theorem epk_41 : ep_41 = edgePack 0xffffffff0000 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_41 : KnownBin bds_41 := by intro b hb; simp [bds_41] at hb
theorem sub_41 : ∀ b ∈ bds_41, 0xffffffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_41] at hb
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_41] at hb
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605b02d815c4ae05702a85540aa055029854c0a40d202901480a40520268b3409a04b0a503280920c60e3011808a0a9700d0001 0x3c5281d28c0301d0700a834130190580b04c054220260c0110b80805403c2601c1100d0380595c028aa00e0d0072880425401822006090030281ca5a0e12b06c4f8352640292d008950664983124a1785e0b02d056158260a41284e09026846130210941004607c22836110180840b83e0501d0240d80c0640482e014168080780203bb3b4fd71a5e9ed1f2868790a4fc5925e1a91efe48778a3fb811dd9c8deb84675794fa90a5d3251e8a2873d93f9a89dcac4de402671a92f89895c1249dca246dd84f6ac25b3c11d83086b503f5501da7c0dd160667e82f38c1599409c9f0463e01f1700d87405c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81686c0d614f088900a003c2704e01a1340588b01412805008110020040080100108200308600c010420002 0x7c4c0182c060b2d25eb296aa256a694a824e9e92a72469a90a523e928ea3a36888ca194a82519d92e084b5f83a7a0d9e02e120b5e01e76065981262044f04460090e8346e0909814680b0e044640b181485c1316844541314844500f1383444111104434130302c 11 2047 5 31 10 1023 18 262143
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa814090c2003c2780f01e03c0780b21602c05809112024040480100184300600a11402802184008008410001 0x341311044f696bd256f24ebc136ee4bba92d764941122e817b985ae415b7852dc13b484ad011b3842c80fb183ac40daf832bc099d825ba078101db6512c35caed42b25caa9429238a28d21124989325a44900f2315c8a551f01484502002c 11 2047 5 31 10 1023 18 262143
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc438054e2804c290510a01400708d09a0340680d01622c0580b01602c0390700c11803003184108010020002 0x12012200149e4953a91a70af4d95d9a2b93256a60ab4b955942a92654a48a74794a8e28d1250a209f4293a8426cfe4c974970292d7e07cfa0c9dc153a8293c04c0a084f00b2f0155b0b81a050dc1e1a014764a8640916ca23883c70068da171b02a3583c6a06884091992632a440d05026071842e30054 11 2047 5 31 10 1023 19 524287
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2c9c8c1c0b9b8aaa8a88c7a7170706260606060604440404032292828282805 0x964a83249254aa051540a2a81657020964b13a9526cec06420088595c30258324e244ae481548d2b9185522c9e45134872b90c551201e4195c822a90253200a21f014 8 255 3 7 10 1023 19 524287
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0190b20640c81712e05c0b05602b0d60ac148a90520a41482904a494128231441881085e1bc0742e81c081c 0xb80b94a0f2f11d5da36a505b74096e02e5b83cb547166172c82a5785cae0a95a0b2b0125524ca94894c112991a53b44a50a8060d04c1001814c969590d1a909ed013ac626d884d5f4971a922c30bd84177042e5f85abe0ad7a156e42a5b052b409d6212ac02355842a807d480f68c172f82aa204c1808a840f5001d 11 2047 5 31 10 1023 19 524287
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01586b0541a81502a0540a81312604c0981286504a094110e10c01230308508a01022002104004208010001 0xd2234dc234d9458d8450d714cd6140d2250cf14cce1443e0140313c0303ce035edf35ade356dd352db34eda34ad5346d4342d325ad1256cb23ea123dd013d8513947135cd131cc03ea803dcc02ecb029c6022c40217801a3d016bc054b5034bb054c703cba054c503cc0054c0054 11 2047 5 31 11 2047 20 1048575
def cc_41_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e157c5605415215204e24e04e04e04e04e04644604414214204204204203e23e03e03e0383380342058040040002000 0x2403c8ab5a8a35689a5e8825a87a568525284a4e8424d83a4c8324a82a468224580a44802427223e5223d2512d7f9297f1253f9217d03a7c039660365203166026748253f01e1b0126e04c638247cb44628347b04c7a8447a02c79824690346e2347602c758247415c73954068185c05c600547e34a7db467d13e7c13d65935501323c92a1f9267b85e7905a78856780527784e7704a768467504274836658357302e3182a728260a0227201e5001d7114870944 12 4095 5 31 10 1023 20 1048575
def cc_41_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b03606a1d418931060153890910a01400800e11c0380700e01c028850090920202400610c018011001000 0x8e2348f23d8ea358d83d8d035018149eb4d9e3459d15e9c9529314d8b94a9b9469a9459a05e9885a97856948529404e9304d9283e7503a92036558329182e9102d9082c3382a900268f8258c8240c0228c01e8b81d81b445ba34812345ba488924c88a448724c86a44861288592454a4454a445524c53a3c81a4a812467c829538215524c5aa3c 11 2047 5 31 10 1023 20 1048575
def cc_41_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6302b86e0b06a1a8281a02429024090202801e1781e0781e078145408e120c61180601044010002 0x2a28bd5045aa722b52d14a7e69d1834da5126c18925aa48b49241a40a6a3c5249c28b47141a309ed144d6860b541056a00274a01368007d3f0399b8194d40c5540891e0248e8124ec112600293804c9b0264680926605932024980284b80f25a0692c02c958124a80716a470dc2348e01249cd10060891b02455126108092360981902c 10 1023 5 31 11 2047 21 2097151
def cc_41_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa41482904e29c1306604c0981208cc180300508a0140242480900c3180300600a1140204400610c010410801 0xae83cae03454a440c82c21024b4b4db4345b395ab3156b294eb194d9f9458b942b005eaf85aaf056ad852ad0469f845ac83e7703aac03658832ab82e3482aab02610822aa81e8b81da9948a9144a785ca6a38a6234a10341114411340a204ca135001a4c0184c 11 2047 5 31 10 1023 20 1048575
def cc_41_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe03c0380700e0199720e40c8180b00584b0150aa0521a0340270cc12b8500909011c23046008210020011801 0xa785cbea38be234bd938bd134a10346e2345aa4c93a3cb912db8125b2029938210d344b9244b82340d14ca7a44a2034c135ebfb5abf356bcb52aab4e9334d6da3dbc23abba39bb238baa36ba235b9a3480231b894db79452813db7139b693544931b605eb5852b284ab1849a004693041a0036ad0355484c950149d85c9c034b23449b044b1148b0944950489801c 11 2047 5 31 10 1023 20 1048575
def cc_41_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd7198b20e40c43882f15a2b0348e90501a01386704e0945282504a0903202023e17c0f81e085c08010020002 0x19f45ec2a2eea8d76fe6b34e355d39a8e98976204b2de255d2928e909374648ba215d4c8ac950557422a3a005ecb82ee8013b3e0939a042cc020d980ea8206c0b054c681a6300d3360b99905cc481a0c0520b62898b024cb12a00c15314069300406901a6281716e0798b144c68a6e305171409b89045058ae00c0533a4bb9c255ca8aee1056b342ad98155b58a74e450b2e0bd9505dca02756c12b2608d29042c901f6440f720078f003ac781b6380d710068b6032c38171bc0ab0c04c26022c280f6100770247180234 11 2047 5 31 11 2047 21 2097151
def cc_41_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9209208a453c5205014e14e04a24a04a04a04434404404404214203e20f80e00e00e0083080061060041040040021001 0x1be13dde89aedc0e72c063ac45ecaa2ed44d3792693c8345bc9a0f1c9778c4aae024de2924f10916144825a14de18a570852782291c0146df8a2ef051126283b805adb02ce8015b2a0a3a0046da822db00fa740640a05ccd8226dc953320a9b4238d991a4a80e0142a8b703c6901a6e8977724abb815edb0aee7c557082a56714aa18a36d415b3e0abb204eaf8256c411a62085b003e7901d6bc0d97e065ae02e398156b409858045ac01ec200eea44e350269420346012a301140066b80305c 12 4095 5 31 11 2047 21 2097151
def cc_41_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40d05d00cc1cc0c81c80c80c80c80b45b40b40b40b40b40b40a05a00a002202001c11421010c10c0081080080002000 0x1e215c784551e014c77c061de01400c4d003124760571d7154758531d51440f8051d105c740151cf04c7381100d01c76c8f5d923a81c8da0523581057a0315d808571fc15a7ec559fa1557e4551f31527c8539ef14d7b8531e814a79c519e414578c511dd1427704f9db13d7684b9d912d1fc075d401a74c065d2018734059cc01572c0500c01153c170b84546f8551bd1442e09705b1440c0d719634c 12 4095 6 63 11 2047 22 4194303
def cc_41_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0f0cdc8a5a0a0a0a0a0a07d787878555050505050502d282828050000000000 0x805548014c7fd447f8187f4147e15c7c14c7954475c18740147e15c7dd4c7d9447d4187d0147c55c7c1547ad447581873c147b55c7b1547ad447a8187a4147995c795547814c7541873814 8 255 3 7 9 511 20 1048575
def cc_41_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4149290520a4138a704e09c1382704648c110610c01801001f0be07c03e0700c11802845000500000000000 0x22135c880d421f05c8781421b0388680d2174588591421504c8501000313c00c4f01323c1200f22335e888d6a1d356870d4a1934e860d2a13346848d0a1023e7688f61113e7704f61112e8404a6071228144860f03e8380f60d03c18c0e4470358300ca0b0318280c20813c8184f2011547c4531e6144760061d1014 11 2047 5 31 11 2047 22 4194303
def cc_41_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01a0340680d01a0340680d01051f0bc1780f01e03c0780f01e03c0704b19602c00a81002000200000000000 0x8fd2f47c96a3d4ad1e2528ed2747492a3948d1c2428a51f3b68f634275199398449b3b64c61124d1512512816c6e0a63604a2f8218209240c4d048078098307e0ae402551e0298f59440340c07c0523447d19a3d8411abb28ca322bd1895a8c0ab45e54a2e29d1694a8b0a345650a2a26d081358a4973b24b48503b1401989c0a8280462509112044 11 2047 5 31 10 1023 21 2097151
def cc_41_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83f03e07a1f03d87b0722778e81c0b806c2d81b03606c0d81b03606c0b15602a1540a8150281500a000a000 0x1eb340970d400324c00c530220441080926945e9a116a6345698914a5934e910d366124d8e8926132459809065f23d9788d65d15a96c55a5a14e9205365a13e9644e6541329484c65804d1a41244e04595c1056f03d5140d49d01d1040565514c94c5324e13c9344d24c12c92c0624a01400c5100312491c9364324a95091a5224594457a5015a93c55a4915292053a4714d9184fa2b13a9144d9dd1329104ba4312d2240764201990405418011 11 2047 5 31 11 2047 22 4194303
def cc_41_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81e87d04b890320230c41843082103e27c0f81f03e07c0f81e0bc01b0300600c01803006004404208000800 0x1a09944b5ea21ad50ed5a826a536b4e91da6d029368048b0ca3d9fd1ccfc8d6384633c14a9dca4cb451a472832d1369c09aae21354608a2803d9f41ccf80d467063261249549a4a65124c2913a8189d00a0320b27a4b53ca569e1274ee9365948b21a429d8af4e656a722ad389529c0a34b25166f27d1693a9b89b3d04ca6d25d2192d278168860948f03b360199ac0a842046674b9332509942e4c81425c268f5a44 11 2047 5 31 10 1023 21 2097151
def cc_41_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f07d0f62ec0ff1f03c1780e85d0381700e01c0380700d85b03601e8380700e01c0380700e008a08410001 0x8051400335c00c5700a45416c5529c45ea39176a335da20d6663355a88d46a125d8f89661d255a809469f24da789169d15ea505769d14ea7052697142a545067913a96c4da9b05d1cc16454055a68145b90496701047a0190e00469815ca585700315400c4929325da3496a97256a549569415ea4c5769214e9c452a9114692450a9013e8bc4ea8f1367cc4ca8e12ea344b49301da300668b01509804686238a148d25c134a100e283034780d11e024c 11 2047 5 31 11 2047 22 4194303
def cc_41_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09a19a09a09a09a07347207207017006e16e06e06c13d83a1381380361360360360360360341058040021020001000 0xc8d2bf34daf4d2acc346b28d16c925eb2096ac7256b0494ac024eafc936be23eaf48f63812daf04a6bb1257744850002dae80a6b90252ac085f84547e09700b450a9d17a9345d9a4d36b7349ad8d1682341ad4976b425588c936b3249ac89163c241ab856aad159a7455a93151a7451aac1456e81659d051168136b1049ac01146f041a60512961549304e030120ab897aad25da709568d2529e892a5d246ab055a9c155aac53a7314aaa851a50142aa44fa3113aaa04d9fc132a9c4ba8d12d1ec0a439021264076a6019a940542c0119704d201254 12 4095 5 31 11 2047 22 4194303
def cc_41_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1782f05e0bc1592a0d40a8148680ce19c130641480238400708e0182300600c0180300600c018009410001 0x2dd15cb70542db05cb68142d6234b58d400324c00c931eb1442a4d10dc244b7d17ade45ab6515ad8452b4cd3abe34db5c96ad5256b5093ac024db508fad3239b308caca231b485362d14984c516d1141a004f65e135b40134ee049354116cf0415a00e53c0313ec0a4c8021b34932cb24cb188f2c5128b10492c3028b0809003244 11 2047 5 31 11 2047 22 4194303
def cc_41_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa9f03e07c0f81f03e07c0e4bc0780700dc2fe1e0bc0742e05b0b606c0c8990320640c8190320640c040c000 0x3076bb81b5ac2dab612d57084bd83a5dc19275ce92b0548d60a42c111f6068f63c25b81129c0492be64850a05b80029bfc1296c086d64697d138be49a5f00e2f7068f014c2a9a05fad7afc6b57db56bd9a95cad3abf69b7724abb524da891abf4836a236b991ad025365f28b0c93dbd49cde84d62b262b48494f4209b60f6f3073790353a818d8c8d2cd46965a44b19245d60a2ea0485aa30bc1ad5ded5aee69d76b4db4da2d7ad0aec4bd74a5aba12b5ce94ae648d69a45b951f57a8f63a25b72129b8c92bd0484fc0726483141816dc40a6e104a58821 11 2047 5 31 10 1023 21 2097151
def cc_41_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8007e17e07e07e07e07c17c04d84c04a148146146044144040209c080061060041040021020020020001000000000000 0xb188e0b703cc80d7b1f35dc48d5703352bc0d2ad7346c7895b12255c7493ae924ac7091ac8242c6c8fb0323d8f84b71a129c64495fc1214540f4d30354400b718029c5c094bf021b588d00335c00c97201154300150d2034c4917b0445dc54d76fc359b64d5714351c4c97b0825dc4c93b12249c2c90b09241bbc8ead5236c445763115987455710151ad05369e145c3c174f20593781570e051718135a30454500b4d1025c309730a25c00c95003234 12 4095 5 31 11 2047 22 4194303
def cc_41_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x962cb025812c096046163011808c04602301180822c1020810408204102080f057803c00e407003801b04d806813400260082001 0xd008e33f2349704d334038cb40d24c23ccec4a33a124ccc0a32c024cd88e335234cd04e3331345080d12a23ccbc4a32e124cb40a32c024d251774745ad3515b4b455d28d7b4935dd20d3b4734dbd88f74623ad148e744238d0c8db42235d048d2c1231a084f73e13acf44e73c138ce44db38135cdc4d2491315e40f73203acc40e730038cac0db2a035ca40d1290317e0570b805cc6d17b0745db7cd3727349c98d16f6341c8096b1f259c4c95b07251c4c91b1e245ad45769f15588c53725149c905162f14171c175a405538013723049c88114f0041c309130a254 13 8191 6 63 11 2047 22 4194303
def cc_41_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f02aa521a0340280500a01386704e0983302601d8380684d0181300584b014114a2805000500000000000 0xd9917b6545dd6915747452d90d5b5a355d8cd3b4734dbf08f762239d848d6c8231a204f760139d7c4d6501315fc0f75e039d740d53103100cd700335c4c11714f05cd6917b4845dd6cd7b4a35dd6cd3b5a349d34d0b4b341d64976e9259b6495758251d5c5767315998c55756151d5417b5405dd4c1715f05953815752052d4414750050d38d734c35c00cd5003344b588d340138cec4d336038cbc0d2c623ccfc4a33a124cd40a32e024 11 2047 5 31 11 2047 22 4194303
def cc_41_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x3c0f03c0f03c0f015448501308060000000000 0xd8d17b4945dd98d6b65359d6cd5b49351d6cd1b64345b7c9376d249db0916e72419a45376b149da85167114154413769049da01155b041d38d134c35453c17130050b188e2d62349304e25c1344a80e142034 10 1023 5 31 11 2047 22 4194303
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_27 (Nat.sub p 864)) (cc_41_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_41_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_41_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_41_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_41_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_41_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_41_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_41_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_41_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_41_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_41_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_41_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_41_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_41_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_41_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_41_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_41_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_41_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_41_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_41_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_41_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0x368493b4245da0a4ed051768093b4045005a7ebb17b5d8bbaeb56d75a76ba8e75d46bae939d749aeba0e75d06a00b4bd41a76a0d27504bba8251d40aeea0547500bda805dd402e6a014b500a3a8050005a3e9cd73298ada635cca62ae52d7b296bb94b4eca5a6e528eb2947394a38ca51b6528d7294699fa38cfd1a6524eb2927394938ce8946744932926d94935ca49a6668e33346999938ccc9a6520eb2907394838cb0946584932c05196024ca41b6520d72906800b43c89a4e44d172229391145c8824e441140149f8bb5ec5daee2e95b1749d8ba46c5d1f62e4a71724b8b829c5c1280292f0e6bb87351c392761c9270e2bb87151c382ee1c1440148f8625cbfdab614972ff6ab7fa5ebfd2edfe93aff48d7fa3ebfd1edfe4a6ff24b7f829bfc1280290ef26bd7935abc9ab5ee4e2f72697b838bdc1a5e4d4af227379135bc81cde40d40147f70b5ab85ab5c2d3ae169b70a5eba8145d4092e14b570a56b85295c291ae147d70929b8492dc20a6e104a00a3bb3e2f59f16ada2b96d150b682e5b4142cf8ad67c52b3d2d5acd42cf4ad67a3eb3d1cd9e536cf2836784db3c208028decd4995cb46b2d26572d16b94bd5ca5aae52b5848f2c225161124b0814584092b94a55ca4eae526d728fab947b5c929ae492d720a6b904a00a33ac1a4d60d16b04bb58255ac124d60916b009358045004a7d4a97aa54bb52956a94a754a51aa527d52936a949754a066a502a0094ba69aed34d469a4bb4d251a6926d349169a29d4d149a682ed341440128f4c15ca2d2b52c5728b4ab4595ea2caed1653a8b28d4593ea2c9b5164ba8b25b45819a2c0a80250e7c6bd3e35a9f1ab5068e28346941838a0c1a4f8d4a7c49b3e2459f11ccf88d67c0733e0350049fcd696a6b4ad35a4e9ad26cd657a740313a0149acad4d655a6b2a5359469ac9f4d64da6b25d358199ac0a8024ee578bd2bc5a9912e4c8942640b93205095e2b4af14a5749b2ba4195d1ecae8d6572b52e35095cab4ae4fa572732b84d95c208024de5529920a4694ca6482916412bd2095a904ab4944f24a2692512c9280c494052412a52094e904a6c824fa4126d2092e90496c820664102a009338d92f46c96a364ad1b2528d92746c92a3648d1b2428d814c6c0940125f13a3e89d1ec4e57a272b51395689ca944e53a272951394689ca144e4da2725d1381989c0a8024ae2409112044829af414d6a1e6b90f3508782e43c1420a6ad053528681c4340d20a69d0534a8522c429142140990a040829a3414d0a0a25d051298281f4140f60a0790503282818c140c00124f0413c72d1b40c4f1cb46ae595e72caeb96571fd2a8fe94c7f4a23fa061fd028e595a72cab396555cb2a8fa15c7d0a63e8511f4030fa01472ca9396539f02b8f815472ca6b96531e92b8f49547a4a23d2061e9028e594a72ca33ca571e52a8e594572ca23bc571de2a8ef14c7780c3bc051cb284e593e72c9eb964b9cb25aea95c754aa3aa531d5288e581a72c0cb96061ce0b8e70547382639c111cb02ce581572c0a00248dbc692de3456f12eb78955bc492de2456f0a5378525bc290de1466f0a2b7a4f5bd26ade14400427b58975ac4aad615e6dd2a358575ac0acd9a386cd1a358139ac08cd603e6b01b3580b9ac04cd601e00425b3ed75a8270d413467da8b3e9759f4a2cfa4d67d22b3e5759f2a2cf84e67c2480211d844bac225566c2e308559990b8c21556102f32c951840bac204e610233080f98407ac203c6101b3080d58929ac494562ca23121358908ac2034610173080998403cc201d00421ad6d7980470c02345adad2d6d597a470bd2345e89c2f44d16b6a4b5a3a5ad1cad68e16b46cb5a355ad1a2e49116b29ab82345aca2ad64e56b26ab585e5ac290020fd5569aaab45554ad2aa5595529cb2344554a6ac252161288aa85e5542d2aa1595c078ae034554292aa1195507caa836554172aa0995503c0083b548a42a45113f8bc9fc5a53c2e27f1594c470a62344fe2927e9353f4829f94d4fca0a7e4f53f26aa204c4fc2d284d413f0ac9f83e4fc1c8020dd1769a8bb454ec2222e579172a49c04c45ca326c1311728a8b85e4c816264091170b49805045c2b2540f12a0689502c4a812254071170a48b84e49da222e1351707c8b83645c1722e0b5170588b82645c12a348f51a46a8e2344681ea340d5170488b81e45c0e8020ccfe6b47f3563f92f222931114887f25a3f92b2169310b4888592842c921fc948fe49c7f24d3f9261fc928fe48c7f24540925204918fe4887f2423f8949fc4940105e7234a391a31c84f8f96887213d3902f1e6130f30887982c3cc121c8168e40ac72052390271c8128e408c7582c3ac121c8108e406c7395c39caa1c80b8e404c7201e004159c2520e128865b5e32dad196d58cb6a46e23432da7196d28d68b06b450358a61ac500cb68c65b4232d2d1a4940cb4ac6593d338a619c510cb2626582e32c1480209ca06945034631c1e1404d8c5078501352802f140174a00b8600542802d140158a00aa5d23a2e91b174094a00a85b85c2dc1e140148b54705004e2c82e164150a0094500462b02e158150ac0585602428021152930a94885003e295a214c8d0a50a85003d28017140098a003c5001d004118fa9287d48c3e95e1f4ae8fa5707d2b43e9561f4aa92a4e89526c3e9541f4a90fa538902b8481541f4a50fa5188a2b8451542289e1144d07d2843e93e218ae10c5507d2743e936200ae10055080298401441f4990fa0f87d0640081f1752d0ba9585d2742e936174970ec9505d25a2e85e1742d0ba1587007838034174290ba1386a0b8350541a81e0d40d05d0942e846174210ca930654882e83e1741d0ba0d8600b830054174190ba0985d03c0081b16ca20769783b4b42ab5c155a80aa970554a01da560ed290a28e0514681da4e0ed250769183b48425a4c12d220768f83b4742403c0ed1b08a570452a81da320eca50845003b28c2002c0ec1d07c4c03b06c1d81e0ec0c80205c024b4012560dc120044f8022641a02c008930640b00224a181480082f05a1302d0880105a0082b04e130270881383c09c1a0041480209c0104d008260441100209401046008228385281c28c0e0150082203213019058010420081f02a130150880103a04c180040d80d0b8068540342601a1100d03801032028ae0145500205c0325401ca200c1100205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 878 bds_41 (dagTraceF m_41 s_41 7 f_41) (cur_41 0) s_41 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_6 : treeBlockF 192 224 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_7 : treeBlockF 224 256 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_8 : treeBlockF 256 288 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_9 : treeBlockF 288 320 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_10 : treeBlockF 320 352 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_11 : treeBlockF 352 384 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_12 : treeBlockF 384 416 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_13 : treeBlockF 416 448 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_14 : treeBlockF 448 480 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_15 : treeBlockF 480 512 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_16 : treeBlockF 512 544 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_17 : treeBlockF 544 576 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_18 : treeBlockF 576 608 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_19 : treeBlockF 608 640 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_20 : treeBlockF 640 672 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_21 : treeBlockF 672 704 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_22 : treeBlockF 704 736 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_23 : treeBlockF 736 768 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_24 : treeBlockF 768 800 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_25 : treeBlockF 800 832 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_26 : treeBlockF 832 864 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_27 : treeBlockF 864 878 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nj_41_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_5 (fun _ h1 h2 => treeBlockF_at nb_41_6 h1 h2)
theorem nj_41_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_6 (fun _ h1 h2 => treeBlockF_at nb_41_7 h1 h2)
theorem nj_41_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_7 (fun _ h1 h2 => treeBlockF_at nb_41_8 h1 h2)
theorem nj_41_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_8 (fun _ h1 h2 => treeBlockF_at nb_41_9 h1 h2)
theorem nj_41_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_9 (fun _ h1 h2 => treeBlockF_at nb_41_10 h1 h2)
theorem nj_41_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_10 (fun _ h1 h2 => treeBlockF_at nb_41_11 h1 h2)
theorem nj_41_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_11 (fun _ h1 h2 => treeBlockF_at nb_41_12 h1 h2)
theorem nj_41_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_12 (fun _ h1 h2 => treeBlockF_at nb_41_13 h1 h2)
theorem nj_41_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_13 (fun _ h1 h2 => treeBlockF_at nb_41_14 h1 h2)
theorem nj_41_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_14 (fun _ h1 h2 => treeBlockF_at nb_41_15 h1 h2)
theorem nj_41_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_15 (fun _ h1 h2 => treeBlockF_at nb_41_16 h1 h2)
theorem nj_41_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_16 (fun _ h1 h2 => treeBlockF_at nb_41_17 h1 h2)
theorem nj_41_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_17 (fun _ h1 h2 => treeBlockF_at nb_41_18 h1 h2)
theorem nj_41_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_18 (fun _ h1 h2 => treeBlockF_at nb_41_19 h1 h2)
theorem nj_41_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_19 (fun _ h1 h2 => treeBlockF_at nb_41_20 h1 h2)
theorem nj_41_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_20 (fun _ h1 h2 => treeBlockF_at nb_41_21 h1 h2)
theorem nj_41_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_21 (fun _ h1 h2 => treeBlockF_at nb_41_22 h1 h2)
theorem nj_41_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_22 (fun _ h1 h2 => treeBlockF_at nb_41_23 h1 h2)
theorem nj_41_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_23 (fun _ h1 h2 => treeBlockF_at nb_41_24 h1 h2)
theorem nj_41_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_24 (fun _ h1 h2 => treeBlockF_at nb_41_25 h1 h2)
theorem nj_41_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_25 (fun _ h1 h2 => treeBlockF_at nb_41_26 h1 h2)
theorem nj_41_27 : ∀ i, 0 ≤ i → i < 878 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_26 (fun _ h1 h2 => treeBlockF_at nb_41_27 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 878 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 878 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := nj_41_27
theorem lb_41 : LowerBin m_41 s_41 g_41 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def g_42 : Nat := 0x1117153f135f1fff
def ep_42 : Nat := 0x2480ac00000042800000ca00006002a004c00e00006040c020a0e0011121030130010001114150010501000
theorem epk_42 : ep_42 = edgePack fullMask g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 9, g_28), (m_29, s_29, 9, g_29), (m_35, s_35, 8, g_35), (m_33, s_33, 8, g_33), (m_36, s_36, 8, g_36), (m_38, s_38, 8, g_38), (m_39, s_39, 8, g_39), (m_30, s_30, 6, g_30), (m_31, s_31, 6, g_31), (m_40, s_40, 8, g_40), (m_37, s_37, 8, g_37), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_25, s_25, 5, g_25), (m_41, s_41, 8, g_41), (m_26, s_26, 5, g_26), (m_34, s_34, 6, g_34), (m_32, s_32, 6, g_32), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_29
  · exact lb_35
  · exact lb_33
  · exact lb_36
  · exact lb_38
  · exact lb_39
  · exact lb_30
  · exact lb_31
  · exact lb_40
  · exact lb_37
  · exact lb_19
  · exact lb_20
  · exact lb_25
  · exact lb_41
  · exact lb_26
  · exact lb_34
  · exact lb_32
  · exact lb_8
  · exact lb_9
theorem sub_42 : ∀ b ∈ bds_42, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_42_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fbcf15f3219e43fe6b78ae4e8d11c02337020673dacd81d8271ad06952fe2a56114943258754923c8b2e5091a9ef463ba486f500c27895167256983d3b45f36887ed0a2da07b94005e00001 0x6b780d6b01ace0358c063780c6e018d6031a8063380c66018c6031880e2f81c5e038b6071680e2b81c56038a60714805b780b6b016ce02d8c0daf81b5b036ae06d4c15a782b4e0569a029bc053580a67014c60697c0d2d81a57034a61693d492685a4b0b4921691c252285a434c482908fc3d1d87a3746466025bc04b580967012c60657c0cad81957032a61653d10a68394b072921651c2ca283943072822e4fc1c9d8793707266844bc1c959f12707246021bc04358086a010ce0219804318185f030b60615c0c298284f0b09c0a134141f8583e050760a0e4141982832050620a0bc141582827050460a07c140d8281705026071a80e330dc5e118ba13154262900b7e016f402dd805b901b6e036d406d980db104b5e1f6ba12d7015ad07b561b6aa1ed5025a902b4e0569a029f8053d00a76014e4069b80d3501a66034c412958252a84a4e0949a128f8251e84a3c054740a8e4151c02a360546a0a8d0151902a31054604a5347ca28e93d072723e4d41c988a92d072524a4941c908087a010ec3617814290284a05092221181420888360506a0a0b414150282905050360981412908240504213174262d04c56098aa02df805bd00b76016e406db80db501b66036c412d7825ae84b5c096b41ed587daa8fb54056a40ad3815a680a7e014f4029d8053901a6e034d4069980d3108a5e094ba36938252685a3e0947a168f0151d02a39054700a8d8151a82a34054640a8c415180e93d072723e4d41c988492d072524e4941c908087a010ec5417814290284a05092221181420888360506a0a0b4141502829050501209814129082405042035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b700b6b016d402d9c05b300b63016c406d7c0daf01b5b036b406d5c0dab01b53036a412d3c25a704b4d014de029ac053380a63034be0696c0d2b81a530549e1292c252484a470948612904151f82a3d054760a8e4251b84a35054660a8c404b78096b012ce0258c0caf8195b032ae0654c94a78394b1b28e0e50c7c9f8f93d072760e4e47c9b91935072660e4c47c978392b1f24e0e48c04378086b010ce0218c0c2f8185b030ae0614c14278284d050960a11c1422828430507e0a0f4141d828390506e0a0d41419828310105e0a0ac1413828230503e0a06c140b8281301ade035ac06b380d63018de031b8063580c6a018ce03198063180c62038be071780e2d81c5a038ae071580e2981c52016de02dac05b380b63036be06d6c0dab81b530b69e16d382da680a6f014d60299c053181a5f034b60695c0d2987a4f0949a0a92c152482a470548a0a90c152087a3f0f4761e8e4151b87a331f462025bc04b580967012c60657c0cad81957032a61e53c54a68394b072921e51c3ca283943072821e4fc1c9d87937072662e4bc1c958b92707246021bc04358086a010ce0219804318185f030b60615c0c298284f0b09c0a13424260284b050920a11c142282843050840a104141f8583e0507a0a0ec141b82835050660a0c804178282b0504e0a08c140f8281b0502e0a04c063f00c7a018ec031c80e3701c6a038cc071881e2f03c5d0d69a4ad2445a284b41014fc029e8053b00a72034dc069a80d3301a62254bc169683d2b04a522349c3e9347d260ba4a214922e9205d230fa451748812908252084a400547c0a8f404bd00976072b40e56454ab039511528c0e5149c9f039320725a0e4a41c9283921010f4021d8942f028520509a0a124142282841050740a0e44c1b028311304c0a09406bf00d7a01aec035c80eb701d6a03acc075881e2f03c5d116ba2ad6425aa93b51014fc029e8053b00a72034dc069a80d3301a62154bc3e9747d2e05a5a0b4b2169603d2b0aa550f4a82a948852890a501b49c169283d2304a420547c0a8f40cb501966152bc0e57454a703949072840e5041c96839290724a0e484043d00876150bc0a174842e02859050aa0a1481428828501b09c0a108141d028391306c0a0c44c1302825018d403198053700a6a014cc029880d2f01a5a034ac069487d270fa4d0947c0e8e81d1b03a32012d4025981ca6839451f27c0e4c81c96839290724a0e4841424828410505a0a0a414128282101ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02db805b580b6a016ce02d9805b180b62036be06d780dad81b5a036ae06d580da981b521f69e3ed387da587b4a1f68e1ed187da197342014de029ac053380a63034be0696c0d2b81a531949e3e92c65238fa430747e0e8f4151d82a390546e0a8d4151982a31012de025ac04b500967012cc0258c0caf8195b032ae0654c1ca78394b0728e0e50c1c9f8e93e0727a0e4bc7c970392b0524e0e48c1c910086f010d60219c04318185f030b60615c0c298284f050960a11c14218283f0507a0a0ec141c828370506a0a0cc14188082f050560a09c14118281f0503a0a06c140b828150502622d102d2a04a44112980a5102c960292401ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02dac05b500b67016cc02d8c0daf81b5b036ae06d4c15a782b4e0569a029bc053580a67014c60697c0d2d81a57034a63e93c6d258da472a486268fc451e8da3b1b474368dc6d1b08a3521466025bc04b580967012c60657c0cad8195a032ae065580ca98f94f1f29a1652c2ca50d9470b28c3e51484a18993f1127a164ec2c9d0d9370b26c264d4249a109330525e0a4b814968086f010d60219c04318185f030b60615c0c299284f070963611c1c219083f07076360dc1c199382f070563e09c1c119081f070363e05c1c0980d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016d602d9c05b181b5f036b606d5c0da98fb4f3a6963ed1ce1a180a6f014dc029ac053500a67014cc0298c053101a5f034bc0696c0d2d01a57034ac0694c0d290fa4f3649c4292c2d250fa473448c4290c252102a3f0547c0a8f404b78096b012ce0258c0caf8195b032ae0654cc8a78394b3028e0e50c9c9f8393b1f26e0e4cc84978e92d072560e4a47c9396125072460e48404378086b010d40219c043300863030be0616c0c2b818530509e50138142582847050860a108141d8283a050720a0dc4c1b02833050620a09c4c13028250503e0a06c140b8281301ade035ac06b380d63018de031b8063580c67018c6031880e2f81c5b038b40715c0e2b01c53016de02dac05b380b63036be06d6c0dab81b530969e12d3415a584b470968a12d0c053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a606948252384a460948a128fc251f02a3b054740a8dc151b02a3305464025bc04b580967012c60657c0cad81957032a61e53c1ca5839490f28e0e50c1ca08b93f07276224dc1c998792f0f25a0e4ac1c94879271524a0e48c1c908086f010d60219c04318185f030b60615c0c298284f0509a0a12c142382845050860a0fc141d80837050660a0bc14168282b050520a09c141282823050420a07c140d8281705026329701d1e03938232680ed601da803a3c072a0464b01c9000d6f01ad60359c06b180c6f018dc031ac063380c63018c40717c0e2d81c5a038ae071580e2980b6f016d602d9c05b181b5f036b606d5c0da988b4f1169a36d2c45a388b4505686029bc053700a6b014d40299c053300a63014c40697c0d2f01a5b034b40695c0d2b01a53034a42293c452708a4d1b47e128f8151d82a3a0546e0a8d8151982a32012de025ac04b380963032be0656c0cab819532529e0e52c1ca48d947072860e504649f8393b1126e0e4cc88979192d072560e4a4809391925072460e48404378086b010ce0218c0c2f8185b030b40615c0c2b018530509e0a1341425828470508a0a10c141f8983e05076020dc1419828320505e0a0b41415828290504e0a0941411828210503e0a06c140b828131169a12d14053700a6a014cc029880d2f01a5a034ac06948452702a4a0548c0a908051f02a3a0146c0a8c86496839291924a0e4840c2d018561107c0a0c81416828290504a0a084063f00c7a018ec031c80e3701c6a038cc07188462f02c5a098ac371480db501b66116bc22d7425aa84b520569c0ad34053f00a7a014ec029c80d3701a6a034cc06988252b04a551149c36934712604a3e0947a325341ca48694507282324f4449a8a92d07252324941c908186a030cc2213814268883e050720a0c814188282d050520a094141080c7e018f4031d8063901c6e038d4071980e3104c5e098b413158162904b5d096b412d5825aa82b4e0569a029f8053d00a76014e4069b80d3501a66034c422978252e88a4e0949a16930451f04a3d1929a0e52434a2839410925a0e4a4649283921030d40619844270284d1107c0a0e41419028310505a0a0a4141282821018fc031e8063b00c72038dc071a80e3301c62078bc0f17405bf00b7a016ec02dc80db701b6a036cc06d884daf07b5a096ac4ad4835a706b4d0d6982ed284da48bb481368c22d1445a211b421368246d0035268ca491148a12904151f02a3d012f4025d81cad03959152ac0e54454a3039451327c0e4f48c9e039390726a0e4c81c98839301925c0e4880c35018660509a0a1241422828411307c0a0f44c1702829050440a084053700a6a014cc029880d2f01a5a034ac06948452703a4a0748c0e9083d1f02a3a0546c0a8c80cad019561529c0e5241ca1039410725a0e4a41c9283921030b4061584c1f02839050640a0c41416828290504a0a08406bf00d7a01aec035c80eb701d6a03acc075881e2f03c5d016fc02de805bb00b72036dc06da80db301b62136bc22d7445ae07b5a136b21ed6025ab04b55096a82ad484da88a3501369c1ed2825a30db42114ba2a964252a8ca510547c0a8f40cb501966152bc0e57454a703949072840e5041c9e839390726a0e4c40c3501866050ba0a164142a828511307c0a0f44c1702829050440a08406b780d6b01ace0358c063780c6b018ce0318c0e2f81c5b038ae0714c05b780b6b016ce02d8c0daf81b5b036ae06d4c45a78cb4b1168e32d0c053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a60694865278ca4e194961e928652387a4619486469081d1f83a3e054760a8e8151b82a36054660a8c804b78096e012d60259c04b180962032be0656c0cad01957032ac0654c1ca79194e072960e51c1ca1839420527e0e4ec1c9d039370d26c0e4cc1c93869260724a021bc043580867010c60617c0c2d81857030a60a13c142582847050860a0fc141d80837050660a0bc14168282b050520a09c141282823050420a07c140e8281b0502e0a054140980d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016dc02dac05b500b67016cc02d8c05b101b5f036bc06d6c0dad01b57036ac06d4c0da908b4f1369c26d2c91a508b470968c26d0c79a100a6f014d60299c053181a5f034b60695c0d2988a4f1a4962291c612182a3f0547c0a8f404b78096b012ce0258c0caf8195b032ae0654c58a78394b1228e0e50c4c9f8813d072760e4e4449b86935072660e4c464978392b1124e0e48c04378086b010ce0218c0c2f8185b030b40615c0c2b018530509e0a12c1423828430507e260f8141e8282f1305c0a0ac141482823050440a084140f8281b0502e0a04c262e84c5a098ac1315405bf00b7a016ec02dc80db701b6a036cc06d8865af04b5d1769c12d34053f00a7a014ec029c80d3701a6a034cc06988752f07a5a1d4b24e9602d2b12a521d4a24e940752708a4a1d4924a920352312a421d4824a900251f04a3d09478128e8751c92a380946c3a8d4751a04a3209462128c01c9e8393a072720e4e0249b03935232680e4c414970292d0507a0a0e8141c828380906c0a0d4841a028310705c0a0b41c0f02819050240a04406b780d6b01ace0358c063780c6b018ce0318c0e2f81c5b038ae0714c05b780b6b016ce02d8c0daf81b5b036ae06d4c3da787b4b0f6921ed1c3da193b41014de029ac053380a63034be0696c0d2b81a530749e0e934152583a470748a0e90c1d1f83a3b0746e0e8cc04b78096e012d6025a804b380966012c6025880caf8195e032b6065680cab81956032a6065482ca3859460b28a1e4fc9c9f0793b092741e4dc249b079330f2640e4bc1c970292b052540a49c14930292305244021bc043580867010c60617c0c2d81857030a60a13c14268284b0508e0a11414218283f050760a0dc14198282f050560209c14118281f0503a0a06c140c828170502a0a04c140880d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016d602d9c05b181b5f036b606d5c0da992b4f176964ad245da392b4327682029bc053580a67014c60697c0d2d81a57034a60e93c1d2683a4b0748e0e914152183a3f074760e8dc1d198096f012dc025ac04b500967012cc0258c04b10195f032bc0656c0cad01957032ac0654c0ca90e94f1d29c3a534949f8493e25276224e8949b8893625266124c81c978392e052560a4a8149382926052460a48804378086b010ce0218c0c2f8185b030ae0614c14278284d050960a11c1422828430507e0a0ec141b828330505e0a0ac0413828230503e0a074140d828190502e0a05414098281101ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02dac05b380b63036be06d6c0dab81b531169e22d3845a588b47116864ad08053780a6b014ce0298c0d2f81a5b034ae0694c1d2783a4b0748e0e90c1d1f83a3d054760e8dc1d1a83a33012de025b804b58096a012ce0259804b180962032be065780cad8195a032ae065580ca9819521129e4a53844a58494a1128e1251844a1889420d26e1a4d8349a8392f0725c0a4ac1495029270524c0a48c14910086f010d60219c04318185f030b60615c0c298284f050960a11c14218283f0507a0a0ec141b82835050660a0bc141580827050460a07c140e8281b050320a05c140a8281305022035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b580b67016c606d7c0dad81b57036a632d3c95a712b4b1968e4ad0c95a100a6f014d60299c053181a5f034b60695c0d2983a4f074960e91c1d2183a3f0747a0e8ec1d1b83a3505466025bc04b70096b012d40259c04b300963012c40657c0caf0195b032b40655c0cab01953032a44a53c24a71294b0f2944a51c3ca312943092843a4fc749f0e93d0725e0e4b814958292a0524e0a498149182922010de021ac043380863030be0616c0c2b818530509e0a12c1423828430507e0a0f4141d828370506a0a0cc14178282b0104e0a08c140f8281d050360a064140b82815050260a04406b780d6b01ace0358c063780c6b018ce0318c0e2f81c5b038ae0714c05b780b6b016ce02d8c0daf81b5b036ae06d4c9da792b4b2568e18d0c053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a60694875278ea4e1d49614928752385a461d48610908751f8ea3e1d4760c8e8751b86a361d466088c804b78096b012ce0258c0caf8195b032ae0654c1ca78394b0728e0e50c1c9f8393b0726e0e4cc14978292e0525a021bc043580867010c60617c0c2d81857030a60a13c142582847050860a0fc141d82837050660a0bc1c170282d0503e0e078140d82819050260a048140880c5f018b60315c062980b5f016b602d5c05a981b4f0369606d1c0da180a5f014b60295c052981a4f034960691c0d21e523fbe477688dea9198095f012b60255c04a98194f032960651c0ca1ce13f07277144dc1c99bc12f07256cc49c1c918085f010b60215c04298184f030960611c0c21aa03f05076780dc14199302f050561c09c14118381f050360405c14098003f 19 524287 7 127 11 2047 19 524287
def cc_42_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b24108bb5f734bb5f176708ec219bb3ab671e69572cc0d57bf8ac46753c989e9212275a0bf23f740715b4d1a218046297d244dc4888210e061a7ea31278541c88db50aae20c918101200040 0xe2d01c56014dc029a8053300a62034bc069680d2b01a521949c32934251f02a3a0546c0a8c81ca4839410525a0a4a41c9282921030b4061581426828451907c0a0c81416828290504a0a08406b780d6b01ace0358c063780c6b018ce0318c0e2f81c5b038ae0714c05b780b6b016ce02d8c0daf81b5b036ae06d4c65a78cb4b1968e32d0c053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a60694865278ca4e1949616928652385a4619486f89081d1f83a3e054760a8e8151b82a36054660a8c804b78096b012ce0258c0caf8195b032ae0654c1ca78394b0728e0e50c049f8393b0726e0e4cc14978292d052560a4a41c9383925052460a48404378086b010ce0218c0c2f8185b030b40615c0c2b018530509e0a12c1423828430507e320f8141d82837050660a0c814178c82e0505a0a07c140d8281a0502e0e058140980d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016d602d9c05b181b5f036b606d5c0da98cb4f8869632d1e19a180a6f014dc029ac053500a67014cc0298c053101a5f034bc0696c0d2d01a57034ac0694c0d290ca4f8449c4692c55250ca478248c4690c252103a3f0747c0e8f404b78096b012ce0258c0caf8195b032b40655c0cab019530729efc5381ca583947072860e5081c9d8393a072720e4dc349b03933072620e49c349303925010de021ac043380863030be0616c0c2b818535809e0a12d0823828432707e0a0ec641b828332305e3a0b41415828291904ef40941411828210703e0a06c1c0b8281301ade035ac06b380d63018de031ac063500c67018cc0318c0e2f81c5e038b60715c0e2981c52016de02dac05b380b63036be06d6c0dab81b530969e12d341da584b470968a12d0c053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a606948252384a460948a128fc251f03a3b074740e8dc1d1b03a3307464025bc04b580967012c60657c0cad81957032a60e53c1ca68394b0728e0e5141ca18393f07276024dc1c998392f0725a0e4ac1c94839270724a0e48c1c908086f010d60219c04318185f030b60615c0c298784f050960a1243c238284305082360fc141d88837050661e0bc2c168282b050521e09c2c1282823050420e07c140d83817050263e970151e02838210680ad6015a802a3c050a0420b0141000d6f01ad60359c06b180c6f018d6031a8063380c66018c60717c0e2f01c5b038ae0714c0e2900b6f016d602d9c05b181b5f036b606d5c0da988b4f1169a2ed2c45a388b4507686029bc053700a6b014d40299c053300a63014c40697c0d2f01a5b034b40695c0d2b01a53034a41a93c352706a4d1747e128f81d1d83a3a0746e0e8d81d1983a32012de025ac04b500967012cc0258c0caf8195b032ae0654c1ca78394d072960e51c1ca2839430727e1a4f81c9d80937072660e4c81c978392d072560e4a41c9383925072460e48404378086b010ce0218c0c2f8185b030ae0614c94278284b050922e11c1421828411f07e0a0ec441b828337405e420b41415828297204e420941411828210703e0a06c1c0b828131169a12d14053700a6a014cc029880d2f01a5a034ac06948352703a4a0748c0e908051f03a3a0146c0e8c804b5009660d27c0e4c81c96839290724a0e4847c16828291f04a0a084063f00c7a018ec031c80e3701c6a038cc07188362f03c5a098ac2f14805bd00b76116bc22d7425aa84b520769c0ed34053f00a7a014ec029c80d3701a6a034cc06988252b04a550d49c2e935b92604a3e0947a025e804bb0694e0729a1a4f81c9c83932072620e4b41c9483925072423e134142486845050823e0f4441a8582d050523e094141080c7e018f4031d8063901c6e038d4071980e3104c5e098b4131581e2904b5d096b412d5825aa83b4e0769a029f8053d00a76014e4069b80d3501a66034c422978252e86a4e0949a2a930451f04a3d012f4025d834a70394d0d27c0e4e41c99039310725a0e4a41c92839211f09a0a1243422828410905a0a0a47c128282101ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02db805b580b6a016ce02d9805b180b62036be06d780dad81b5a036ae06d580da981b521f69e3ed387da585b4a1f68e16d187da190b42014de029ac053380a63034be0696c0d2b81a531149e3e92c45238fa430747e0e8f4151d82a390546e0a8d4151982a31012de025ac04b380963032be0656c0cab819530729e0e52c1ca3839430727e0e4f4149d829390526e0a4d41499829310725e0e4ac049383923010de021ac043500867010cc0218c0c2f8185e030b60615c0c29818520509e42138142582847050860a108141b868360506a0a0bc14158282a0504e2209814118281f050360a068140b8381605026035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b700b6b016d402d9c05b300b63016c406d7c0daf01b5b036b406d5c0dab01b53036a41ad3c35a706b4b766941ad1c25a306b4370684029bc053580a67014c60697c0d2d81a57034a62293db12588a476a4860e8fc1d1f03a3d012de025ac04b500967012cc0258c0caf8195b032ae0654c1ca78394b0728e0e50c1c9f8693e0727a0e4bc34970392b072520e48c1c9103921010de021ac043380863030be0616c0c2b818535609e0a12cf823828430d07ed00f4141d828390d06e1a0d41419828311f05e0a0ac4413828230703e0a06c1c0b8281301af4035d8063f00c7a018ec031c80e3701c6a038cc07188162f02c5d016fc02de805bb00b72036dc06da80db301b62096bc12d7425a704b4d096980ad2815a482b480568c0ad1415a202b42056820ad003d2d0da59094ac1294415268da4a09492129206d2308a451148812904251b04a35252ba3655474a6839491b28a0e504349e839392526a0e4c40c3501866050b40a1642c2b028510b08c0a114141e8283a050720a0e07c1b02835210680a0c47c1702822018fc031e8063b00c72038dc071a80e3301c62058bc0b17425ae84b5a096ac12d5425a684b4a0969212d206da308b451b6880ad04053f00a7a014ec029c80d3701a6a034cc069886d2f04a5d1349c12934452602a4a054920a920152302a45054880a908152082a400f47c128f474a6839491b28a0e5042496839292524a0e4840c3501866050b40a1642c2b028510b08c0a114a81f028320505a0a0a81414828280904c0a09484120282101ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02dac05b380b63036be06d6c0dab81b530969e12d3815a584b470968612d08053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a606948152782a4e054960a928252384a46054860a908251f84a3e0947a025bc04b580967012c60657c0cad81957032a63653c1ca58d947072864a4fc1c9d8f93707266364bc6c968392b072523649c8c928392307242021bc043580867010c60617c0c2d81857030a60213c142582847050860a0fc141e8283b0506e0a0d414198282f0505a0a0ac1414828270504a0a08c14108281f050360a05c140980d6f01ad60359c06b180c6f018dc031ac063500c67018cc0318c063101c5f038bc0716c0e2d01c57038ac0714c0e2900b6f016d602d9c05b181b5f036b606d5c0da988b4f0969a0ad2c15a482b470568a0ad0c15a080a6f014d60299c053181a5f034b60695c0d2988a4f1149c22934451f88a3e114760a8dc45198da32012de025ac04b380963032be0656c0cab819531129e1a5341ca5839491128e1a5141ca1839411927e0e4ec649b839331125e0e4ac449383923010de021ac043380863030be0616c0c2d01857030ac0614c14278884e0509a121301425828490508e0a11414218284205082020fc141d82837050660a0bc44170282d050560a09c141282823050440a07c140d828170502606d680dab00a6e014d402998053101a5e034b4069580d2904a4e074940e9181d210da3e1b47a065680cab0d94e072840e4f41c9a8392d072520e4941c9082839050620a0b414148282505042035bc06b580d6701ac6031bc063700c6b018d40319c063300c63018c40717c0e2f01c5b038b40715c0e2b01c53038a402dbc05b580b67016c606d7c0dad81b57036a60ed3c1da682b4b056920ad1c15a282b4305682029bc053580a67014c60697c0d2d81a57034a63693c35268da4b1b4923691c35228da435c482368fc5d1d8ba371b466025bc04b580967012c60657c0cad8195a032ae065580ca98394f1b29c0e5341c9f8d93e072760a4dc1c99839320725e0e4ac1c9383923010de021ac043380863030be0616c0c2b818530509e0a1341425828490508e0a1141421828410107e0a0ec141b828330505e0a0ac1413828230503e0a074140d828170502a0a04c063f00c7a018ec031c80e3701c6a038cc07188162f02c5d1169a4ad2445a284b41014fc029e8053b00a72034dc069a80d3301a62254bc1e9683d2b04a522149c3293465260da4a23492369206d230ca451948812908252084a400747c0e8f40cb501966252bc0e5481ca6839490728a0e5041c9d039390d26c0e4c4349303925030d406198142d028590b0ac0a1442c23028452707c0a0c81416828290504a0a084063f00c7a018ec031c80e3701c6a038cc07188162f02c5d016fc02de805bb00b72036dc06da80db301b620d6bc1ed6825ab12b520d69c1ad3435a60db4a0d69236d2035a306b450d68842d0835a090b401149a3e924452284a410747c0e8f404bd009760729a0e5241ca2839410d27c0e4f4349703929072440e4840c3501866050b40a1642c2b028510b08c0a114341f0283d210780a0e4141a82832050620a0c07c170282201ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02db805b580b6a016ce02d9805b180b62036be06d780dad81b5a036ae06d580da981b520569e0ad3815a680a6f014d60299c053181a5f034b60695c0d29b224f1b4963691d892190a3f1347a368ed811c8da375e46a428cc25188096f012d60259c04b18195f032b60655c0ca99294f072963651c1ca19093f1d27a0e4ec1c9c8d9375a26a0e4cc1c98ac12f07256ac49c1c918086f010d60219c04318185f030b6061680c2b81856030a60a12c1425028490508e161181421828410506e160d8141a8282f2805c0a0ac141382823050440a07c140d8281705026035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b700b6b016d402d9c05b300b63016c406d7c0daf01b5b036b406d5c0dab01b53036a412d3c25a702b4b056940ad1c15a302b4305684029bc053580a6a014ce02998053181a5f034bc0696c0d2b81a53034a40a93c252584a4a0948e12918252184a370946c128d404b78096b012ce0258c0caf8195b032ae0654c5ca78394b0f28e0e50c449f8693d072760e4e4449b86935072660e4c444978392b072522249c1c9183921010de021ac043380863030be0616c0c2b818530509e0a12c0423828430507e0a0f4141d828390506e0a0d41419828310505e0a0b41415828270504a0a08c140f8281b0502e0a04c5d2603a3c07270464d01da403b40074780e5008c960392001ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02dac05b500b67016cc02d8c0daf81b5e036b606d5c0da981b521f69e1ed2c3da507b470f68c0ad0c053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a6069487d2784a4e054960a928152382a46054860a9082d1f85a3e0b47a025bc04b580967012c60657c0cad81957032a62e53c1ca587947072864e4fc1c9d839391f26e0e4cc1c98a812f2325a0e4ac1c94a71272324a0e48c1c908086f010d6021a8043380866010c60617c0c2d81857030a60a13c2c270284b0108e0a10c14210283f0507a0a0ec141b82835050660a0bc14168282b050520a09c141282823050420a07c140d82817050261ed2825a300a6e014d402998053101a5e034b4069580d2900a4e0549402918152105a3e054740a8d815190b92d072522e4941c908086a010cc1613814210282d050520a094141080d7e01af4035d806b901d6e03ad4075980eb100c7a018ec0b178162e80b7e016f402dd805b901b6e036d406d980db105b5e1f6ba94d7025a704b4d054ba16964252a8fa510f4941e924252304a410946c128d45cae839590b2aa0e5445ca6879450d27a0e4e45c9a83931010f4021d82c2f0285d0b09c0a1241421028410507a0a0e4141a8283101afc035e806bb00d7203adc075a80eb301d62058bc0b17425ae84b59096aa0ad4425a684b4a0968c12d14053f00a7a014ec029c80d3701a6a034cc069882d2f04a5d134b81e938252687a3e0947a2e5741cac85955072a2124b41c948b92507242021e8043b0585e050ba16138142482842050820a0b414148282505042035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b700b6b016d402d9c05b300b63016c406d7c0daf01b5b036b406d5c0dab01b53036a40ed3c1da702b4b056940ad1c15a302b4305684029bc053580a67014c60697c0d2d81a57034a62e93c3d2587a47174862e8fc351e8ba3b174722e8dc351a8ba3323462025bc04b58096a012ce0259804b18195f032bc0656c0cab81953032a40a53c1ca58394a0728e1e5181ca1839370b26c0e4d41c979192e072560e49c1c9183922010de021ac043380863030be0616c0c2b818530509e0a12c0423828430507e0a0f4141d828390506e0a0d41419828310505e0a0ac1413828230503e0a074140d828170502a0a04c06bf00d7a01aec035c80eb701d6a03acc07588162f02c5d116ba16d6425aa93b51014fc029e8053b00a72034dc069a80d3301a620b4bc32974652e05a5a0b4b2169602d2b05a550b4a8169488d2891a501749c1e9283d2304a420747c0e8f40cb5019660b2bc0e5748cae03959072aa0e5481ca8839501729c0e5081c9d039390d26c0e4c4349303925010f4021d82c2f0285d0b09c0a1241421028410505a0a0a4141282821014dc029a8053300a62034bc069680d2b01a520d49c0a928152302a420b47c0e8e81d1b03a32012d402598349f03939072640e4c41c96839290724a0e4840435008660b09c0a1241421028410505a0a0a414128282101afc035e806bb00d7203adc075a80eb301d62058bc0b17405bf00b7a016ec02dc80db701b6a036cc06d882daf06b5d0d6b816d682dac85b58096ac12d5425aa05b520d6a280d4035a707b4a0968c2ed08452e85a59094aa3e9441d1f03a3d012f4025d81cae83959072aa0e544349f0393d0d25c0e4a41c9103921010f4021d82c2f0285d0b09c0a1241421028410507a0a0e4141a82831 19 524287 7 127 11 2047 19 524287
def cc_42_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa07f7396f2543dc8a3c8a7db08595f772bb6716fbe2d2d9592a630148597d6a4bc9415024c6d42fd277dc4ee821da0633fea64278ba1c959b5242e23b79c63e60a3c80dcd60d5c818c380063 0x6b780d6b01ace0358c063780c6e018d6031a8063380c66018c6031880e2f81c5e038b6071680e2b81c56038a60714805b780b6b016ce02d8c0daf81b5b036ae06d4c3da787b4d076960ed241da383b45076860ed04053780a6b014ce0298c0d2f81a5b034ae0694c352786a4d074960e9241d2383a45074860e904251f84a3b0146e128cc04b78096e012d6025a804b380966012c6025880caf8195e032b6065680cab81956032a6065481ca3849460728a0e4fc549f0393b072740e4dc3c9b03933072640e4bc34970392b072540e49c34930392307244021bc043580867010c60617c0c2d81857030a62e13c74268284b050922e11c5c2282843050822e0fc141d8783705066320bc141588827050460e07c1c0e8281b050320e05c8c0a82813050220317c062d80c57018a602d7c05ad80b57016a606d3c0da581b47036860297c052d80a57014a60693c0d2581a47034861e8fc1d1d87a37154660257c04ad80957012a60653c0ca581947032861a4fc1c9d869370d266124bc249580927092460217c042d80857010a60613c0c258184703086460fc141d8b83705066360bc141587827050463e07c140d8881705026035bc06b580d6701ac6031bc063700c6b018d40319c063300c63018c40717c0e2f01c5b038b40715c0e2b01c53038a402dbc05b580b67016c606d7c0dad81b57036a616d3c2da682b4b056920ad1c15a282b4305682029bc053580a67014c60697c0d2d81a57034a62293c452682a4b054920a91c152282a4305482128fc251d80a3709466025bc04b580967012c60657c0cad81957032a63653c74a68394b072923651c6ca283943072822e4fc1c9d8793707266324bc1c958892707246021bc04370086b010d40219c043300863010c40617c0c2f0185b030b40615c0c2b01853030a40a11c2423028450507e160f8141d8283a0506e160d81419828320505e260b814158282a0504e220981411828220503e0e078140d8281a0502e42058140982812018be0316c062b80c53016be02d6c05ab80b530369e06d2c0da381b43014be0296c052b80a530349e0692c0d2381a430b47e0a8ec2d1b85a33012be0256c04ab809530329e0652c0ca3819431127e0a4ec449b899330925e124ac049384923010be0216c042b808530309e0612c0c23818432107e0e0ec6c1b838331705e0e0ac3c13838231903e0e06c440b8381301ade035ac06b380d63018de031b8063580c6a018ce03198063180c62038be071780e2d81c5a038ae071580e2981c52016de02dac05b380b63036be06d6c0dab81b530969e12d3ac1a680a6f014d60299c053181a5f034b60695c0d2984a4f0949d64934251f84a3e09476128e4251984a3209462025bc04b580967012c60657c0cad81957032a61253c24a75e14dba2980e52c1ca4849470928a0e50c24a103941072802e4fc1c9d8793707266324bc1c958892707246021bc043580867010c60617c0c2d81857030a61213c24275c04db60980a12c1424848470908a0a10c24210284105080360fc141d87837050663e0bc141588827050460e07c140d9281705026035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b700b6b016d402d9c05b300b63016c406d7c0daf01b5b036b406d5c0dab01b53036a402d3c05a700b4d014de029ac053380a63034be0696c0d2b81a530949612928252484a470948c0290c052084a370946c128d404b78096b012ce0258c0caf8195b032ae0654c5ca78394b0f28e0e50c449f8693d072760e4e4449b86935072660e4c444978392b1124e0e48c04378086b010ce0218c0c2f8185b030ae0614c6c278284b0f08e0a10c441f8883d050760a0e4441b89835050660a0c444178282b1104e0a08c1c0f8281b1902e0a04c06b780d6b01ace0358c063780c6b018ce0318c0e2f81c5b038ae0714c05b780b6b016ce02d8c0daf81b5b036ae06d4c25a784b4e0969a12d1c25a280b4301684029bc053700a6b014d40299c053300a63014c40697c0d2f01a5b034b40695c0d2b01a53034a41291c252304a450147e028f8051e8096f012d60259c04b18195f032b60655c0ca98794f072961e51c1ca18b93f07276224dc1c998792f0f25a0e4ac1c94879271524a0e48c1c908086f010d60219c04318185f030b60615c0c298784f050961e11c14218d83f05076220dc14198782f0b05a0a0ac1414878270b04a0a08c14108381f050362e05c140980d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016d602d9c05b181b5f036b606d5c0da984b4f0969612d1c05a180a6f014dc029ac053500a67014cc0298c053101a5f034bc0696c0d2d01a57034ac0694c0d290ca4f0d49c0e92c1d2503a470748c0e90c1d210ba3f0f47c0e8ec1d1d03a370746c0e8cc1d190096f012d6025a804b380966012c60657c0cad8195a032ae065580ca98394f2329c0e52c1ca383943072840e4fc8c9f0393b0726e0e4cc1c990392f0925c0e4b404378086b010ce0218c0c2f8185b030ae0614c94278284b1708e0a10c9c1f8283b1906e0a0cc8c178e82d050560a0a48c138e825050460a0841c0f8381d050360e05c8c0a8281301ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02dac05b380b63036be06d6c0dab81b530969e12d2c25a380b43014de029b8053580a6a014ce02998053180a62034be069780d2d81a5a034ae069580d2981a521f49e22938152582a4a0548e0a918152182a421b47e168f8151d82a3a0546e0a8d8151982a32012de025ac04b380963032be0656c0cab819532529e0e52c6ca3839432727e0e4ec7c9b839332125e3a4b41c95839292124e3a4941c9183921010de021ac043500867010cc0218c0c2f8185b030b40615c0c2b018530509e42138142582847050860a108141f9083e050760a0dc1419828320505e120b814168281f050360a068140b9081605026035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b580b67016c606d7c0dad81b57036a612d3c25a684b4b0969412d1c25a304b45014de029b8053580a6a014ce02998053180a62034be069780d2d81a5a034ae069580d2981a520949f64938252684a3fb047c128f404b78096b012ce0258c0caf8195b032ae0654e98a78394b8e28e0e50e189f8393b6a26e0e4cc24978492d072560e4a42493d7125072460e48404378086b010ce0218c0c2f8185b030ae0614d88278284b4608e0a10ce01f8283b1806e0a0cc24178482d050560a0a42413d6025050460a0841c0f8281b0c02e0a04c0eb501d66018fc031e8063b00c72038dc071a80e3301c62078bc0f17405bf00b7a016ec02dc80db701b6a036cc06d8825af04b5d0969c12d3425a603b4a076920ed201da303b45076880ed081da083b400f4b42e964252b04a510749a2e928252484a481748c22914452204a410946c128d404bd00976072b40e5643cab039510f28c0e5141c9e8393a072720e4e0649b03935232680e4c4649703922250ba2e1547426828491708a0a1044c1e828392506a0a0c4063f00c7a018ec031c80e3701c6a038cc071881e2f03c5d096ba12d6825ab04b550969a12d2825a484b481768c22d145da203b41014fc029e8053b00a72034dc069a80d3301a62174bc12974352704a4d0d4980e9281d2483a480748c0e9141d2203a42074820e9003d1f04a3d012f4025d81cad039590f2ac0e5443ca3039458027c0e4c81c968392a072520e4a0249303925232480e4847426828491708a0a1042416828292504a0a08406b780d6b01ace0358c063780c6b018ce0318c0e2f81c5b038ae0714c05b780b6b016ce02d8c0daf81b5b036ae06d4c25a784b4e0769612d1c25a184b42014de029b8053580a6a014ce02998053180a62034be069780d2d81a5a034ae069580d2981a520749e0e9381d2583a4a0948e129181d2183a420947e128f8251e8096f012d60259c04b18195f032b60655c0ca98094f072960e51c1ca18393f0727a0e4ec1c9b83935072660e4bc1c968392b072520e49c1c928392307242021bc043580867010c60617c0c2d81857030a62e13c14258b847050864a0fc141d8c837050662e0bc5c168282b050522e09c841282823050420e07c140d8381705026035bc06b580d6701ac6031bc063700c6b018d40319c063300c63018c40717c0e2f01c5b038b40715c0e2b01c53038a402dbc05b580b67016c606d7c0dad81b57036a622d3c25a683b4b076920ed1c1da283b4307682029bc053580a67014c60697c0d2d81a57034a61a93c352706a4d1147e228f8451d83a37114662e8c804b78096b012d40259c04b300963032be0656c0cab819530729e1a5381ca68494c072960e5241ca383945072860e5081ca08093f072760e4dc1c998392f0d25c0e4b41c95839270724a0e48c1c910086f010d60219c04318185f030b60615c0c298884f1309a0a12c1424888471108a0a10c14208b83f050762e0dc14198882f050562209c14118381f050360e05c140980b6a016cc029b8053500a66014c4069780d2d01a56034a412938152502a46054842e8f85d1e83939072620a4b414948392505242021a804330b84e050840a0f4141a8282d050520a094141080d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016dc02dac05b500b67016cc02d8c05b101b5f036bc06d6c0dad01b57036ac06d4c0da903b4f0769c0ad2c15a502b470568c0ad0c15a100a6f014d60299c053181a5f034b60695c0d298ba4f174962e91c5d218ba3f1147a2e8ec5d1c8ba371146a2e8ce81188096f012d60259c04b18195f032b60655c0ca98094f072960e51c1ca18293f0527a0a4ec149c839370726a0a4cc14988392f072560e49c1c918086f010d6021a8043380866010c60617c0c2d81857030a60a13c5c270284b0508e0a10c14210283f1707c0a0f414178282b0504e0a08c140f8281b050340a05c1c0b0281301ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02db805b580b6a016ce02d9805b180b62036be06d780dad81b5a036ae06d580da981b520769e0ed381da680a6f014d60299c053181a5f034b60695c0d29d424f174962e91e992191a3f0d47a2e8ee911c8ba37a246a468cc25188096f012d6025a804b380966012c60657c0cad81957032a60e52c1ca5039490728e2a5181ca1839410726e2a4d81c9a8392f7e25c0e4ac1c938392307244021bc043580867010c60617c0c2d81857030a64a13c14258b84705086460fc741e8283b050722e0de781a8283305062640bc14158b027050460e07c140d8381705026035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b700b6b016d402d9c05b300b63016c406d7c0daf01b5b036b406d5c0dab01b53036a412d3c25a703b4b076940ed1c1da303b4307684029bc053700a6b014ce0298c053101a5f034b6069680d2b81a56034a60e93c252584a4a0948e12918252184a370946c128d404b78096b012ce0258c0caf8195b032ae0654c1ca78394b0128e0e50c1c9f8393d072760e4e41c9b83935072660e4c41c978392d072560e49c1c9283923010de021ac043380863030be0616c0c2b818531b09e0a12c3c23828431107e220f4141d828391106e260d41419828311105e0a0ac141488827050460a0841c0f8281b0702e0a04c6d2602a3c05070420d015a402b40054780a10084160282001ade035ac06b380d63018de031ac063380c63038be0716c0e2b81c53016de02db805b580b67016c602d880daf81b5b036b406d5c0dab01b531969e1ed2c3da507b470f68c0ed0c053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a606948652784a4e074960e9281d2383a46074860e9083d1f87a3e0f47a025bc04b580967012c60657c0cad8195a032ae065580ca98394f1529c0e52c04a383943072840e4fc1c9e8393b0726e0e4d41c998392f0725a0e4ac1c94839270724a0e48c1c908086f010d60219c04318185f030b60615c0c298d84f050961e11c14219383f050760a0e4641b8283305063300bc84168282b050532c09c841282823050420e07c140d83817050261ed2825a300a6e014d402998053101a5e034b4069580d2900a4e07494029181d2107a3e074740e8d81d190195a032ac1e5381ca10392d072520e4941c908d82d0505236094141080d7e01af4035d806b901d6e03ad4075980eb101c6a038cc0f1781e2e80b7e016f402dd805b901b6e036d406d980db107b5e196bb24d7025a704b4d074ba1e964252a8ca510f4941e924252304a410946c128d40cb5019660f2bc0e5743ca703949072840e5041c9e839390726a0e4c46c2e828590b0aa0a1446c26878451307a0a0e46c1a8283101afc035e806bb00d7203adc075a80eb301d62078bc0f17425ae84b59096aa0ed4425a684b4a0968c12d14053f00a7a014ec029c80d3701a6a034cc069883d2f04a5d0d4b81e938252687a3e0947a065a80cb30795e072ba1e5381ca483942072820e4b41c94839250724236174142c85855050a2120b414148d82505042035bc06b580d6701ac6031bc063700c6b018d40319c063300c63018c40717c0e2f01c5b038b40715c0e2b01c53038a402dbc05b580b67016c606d7c0dad81b57036a60ed3c1da682b4b056920ad1c15a282b4305682029bc053580a67014c60697c0d2d81a57034a63693c45268da4b1b4923691c45228da4321482368fc3d1d87a371b466025bc04b580967012c60657c0cad81957032a60e53c1ca68294b052920a51c14a282943052820e4fc1c9d80937072660e4bc1c958392707246021bc04370086b010ce0218c04310185f030b6061680c2b81856030a60a11c2c23028450507e0a0ec141d028370b06c0a0cc14179082e050560a09c1411828220503e0a06c140d028170702c0a04c06b780d6b01ace0358c063780c6e018d6031a8063380c66018c6031880e2f81c5e038b6071680e2b81c56038a60714805b780b6b016ce02d8c0daf81b5b036ae06d4c1da783b4e0769a029bc053580a67014c60697c0d2d81a57034a62a93e692687a4b154921e91c25228aa4394483208fc3d1d87a378e466025bc04b580967012c60657c0cad8195a032ae065580ca98394f1529c0e5341c9f8a93e072760e4e41c9983932072620e4bc1c958392707246021bc043580867010c60617c0c2d81857030a62a13e30268284b050921e11c2c228284305082360fc141d8783705066600bc141589027050460e07c140d8381705026031e8063b0bc5e118ba13154262900b7e016f402dd805b901b6e036d406d980db104b5e196ba12d701dad07b56176aa1ed5025a903b4e0769a029f8053d00a76014e4069b80d3501a66034c412958252a84a4e0949a128f8251e84a3c074740e8e41d1c03a360746a0e8d01d1903a3107460065a80cb30b95e072a40e5281ca486946072821a4d81c9a8392d072540e4a41c940b9260724a464901c909284d1908a3a0f4141c8c83505062160b41414928250504213174262d04c56098aa02df805bd00b76016e406db80db501b66036c412d7825ae84b5c096b41ed5865aa8cb54076a40ed381da680a7e014f4029d8053901a6e034d4069980d3108a5e094ba2e93825268aa3e0947a1e8f01d1d03a39074700e8d81d1a83a34074640e8c41d180196a032cd005781ca90394a072921a5181ca0869360726a0e4b41c950392907250124981c9291924072423a0f4141c8c83505062120b414149382505042035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b700b6b016d402d9c05b300b63016c406d7c0daf01b5b036b406d5c0dab01b53036a412d3c25a704b4d014de029ac053380a63034be0696c0d2b81a530749e1292c252484a4709486129041d1f83a3d074760e8e4251b84a35074660e8c404b78096b012ce0258c0caf8195b032ae0654c1ca78394d072960e51c1ca2839430727e0e4f41c9d839390726e0e4d41c99839310125e0e4ac1c9383923010de021ac043380863030be0616c0c2b818532509e0a12c5c23828431907e320f4141d828391906e420d41419828311905e0a0ac6413828230703e0a06c1c0b8281301ade035ac06b380d63018de031b8063580c6a018ce03198063180c62038be071780e2d81c5a038ae071580e2981c52016de02dac05b380b63036be06d6c0dab81b530f69e1ed383da680a6f014d60299c053181a5f034b60695c0d2987a4f0949a0e92c1d2483a470748a0e90c1d2087a3f0f4761e8e41d1b87a3319462025bc04b580967012c60657c0cad8195a032ae065580ca98394f0f29c0e53424a60394b072920e51c1ca283943072840e5041c9f8793e0727a0e4ec1c9b83935072660e4c804978392b0724e0e48c04378086b010ce0218c0c2f8185b030ae0614c3c278584d050960a1243c2385845050860a1043c1f8283b0f06e0a0cc64178282b1904e0a08c1c0f8281b0702e0a04c35a207a54094881a5301ca20792c07248035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b580b67016c606d7c0dad81b5a036ae06d580da983b4f0769c0ed34053780a6b014ce0298c0d2f81a5b034ae0694c65278ba4b1748f0090c351f86a3d174762e8e85d1b8ba360d46a468cc04b78096b012d40259c04b300963032be0656c0cab819531929e3253454a58794a1728e1e51864a2919430d27e1a4f4549d8793a1726e2a4d8349a84934232660e4bc1c970392d010de021ac043380863030be0616c0c2b818532509e0a12c5c23828432307e0a0ec5c1b828332705e0a0ac6413828232303e0a06c640b82813 19 524287 7 127 11 2047 19 524287
def cc_42_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1836da676c6995e3a2c8d24fe91a5b465da0065 0x35bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b700b6b016d402d9c05b300b63016c406d7c0daf01b5b036b406d5c0dab01b53036a412d3c25a703b4b076940ed1c1da303b4307684029bc053580a67014c60697c0d2d81a57034a60293c5d2584a47094860e8fc1d1e83a3b07472128dc251a83a3307462025bc04b580967012c60657c0cad8195a032ae065580ca98394f2329c0e52c1ca383943072840e4fc349f0393d0725e0e4ac1c95039270d24c0e48c04378086b010ce0218c0c2f8185b030ae0614c94278284b1708e0a10c641f8c83d050760a0e4641b8e835050660a0c464178282b1104e0a08c1c0f8281b0702e0a04c06b780d6b01ace0358c063780c6b018ce0318c0e2f81c5b038ae0714c05b780b6e016d602da805b380b66016c602d880daf81b5e036b606d680dab81b56036a606d4825a784b4e056960ad2815a382b46056860ad08053780a6b014ce0298c0d2f81a5b034ae0694c05278da4b0948e1290c151f82a3d054760a8e4251b84a35054660a8c404b78096b012ce0258c0caf8195b032ae0654c94a78394b1b28e0e50c7c9f8e93d072760e4e47c9b8e935072660e4c464978392b1124e0e48c04378086b010d40219c043300863030be0616c0c2b818530509e42138142582847050860a108141f8883e0507a0a0bc14158282a0504e2209814118281f050360a05c140980d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016dc02dac05b500b67016cc02d8c05b101b5f036bc06d6c0dad01b57036ac06d4c0da904b4f0969c12d34053780a6b014ce0298c0d2f81a5b034ae0694f2125e324ac44921291c252304a4309482128dc251b04a35012de025ac04b380963032be0656c0cab81953a829e0e52e40a3839431127e1a4f41c9d839391926f9c4d41c99839311925e0e4ac449383923010de021ac043380863030be0616c0c2b818536409e0a12d2023828431107e260f4141d828391f06f980d41419828311f05e0a0ac4413828230703e0a06c9c0b8281301afc035e806bb00d7203adc075a80eb301d62018fc031e8063b00c72038dc071a80e3301c62098bc1317405bf00b7a016ec02dc80db701b6a036cc06d8825ab04b55096a812d4825a884b500968c12d14053f00a7a014ec029c80d3701a6a034cc06988252b04a550948c12914252204a3e0947a2e5741cac87955072a21a5341ca48b945072822e4f41c9c88935072621e4b41c948b9250724236174142c87855050a22213414248d84505082360f4141c8883505062160b414148d82505042035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b580b67016c606d7c0dad81b57036a612d3c25a704b4d014de029ac053380a63034be0696c0d2b81a530948e12918252284a370946c128d4251a0096f012d60259c04b18195f032b60655c0ca98794f072961e51c1ca18893f072762e4dc1c998792f072561e49c1c918086f010d60219c04318185f030b60615c0c298784f050961e11c14218883f05076360dc14198782f050561e09c14118381f050362e05c140980d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016d602d9c05b181b5f036b606d5c0da984b470968c12d14053780a6b014ce0298c0d2f81a5b034ae0694c252384a460948a12910251f84a3e0947a025bc04b580967012c60657c0cad81957032a62253c1ca58894707286224fc1c9d88937072661e4bc1c958b92707246021bc043580867010c60617c0c2d81857030a62213c14258884705086220fc141d88837050661e0bc14158d827050460e07c140d8c81705026035bc06b580d6701ac6031bc063580c67018c60717c0e2d81c57038a602dbc05b580b67016c606d7c0dad81b57036a62ed3c05a584b4709686029bc053700a6b014d40299c053300a63014c40697c0d2f01a5b034b40695c0d2b01a53034a40e93c1d2703a4b074941291c252303a4307484128fc251f03a3b074740e8dc1d1b03a3307464025bc04b58096a012ce0259804b18195f032b60655c0ca98394f072960e5281ca387946072860e4fc8c9f0393b0726e0e4cc1c990392f0f25c0e4b404378086b010ce0218c0c2f8185b030ae0614c5c278284b0f08e0a10c941f8283b1906e0a0cc5c178b82d050560a0a45c138e825050460a0841c0f8281b0702e0a04c06b780d6b01ace0358c063780c6b018ce0318c0e2f81c5b038ae0714c05b780b6b016ce02d8c0daf81b5b036ae06d4c6da780b4b0968e12d0c053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a606948152782a4e054960a928252384a46054860a908251f84a3e054760a8e8151b82a36054660a8c804b78096b012ce0258c0caf8195b032ae0654c5ca78394b0f28e0e50c949f8393b1f26e0e4cc6c978d92d072560e4a46c938e925072460e48404378086b010ce0218c0c2f8185b030b40615c0c2b018530509e0a12c1425028470b08c0a10c141f9083e050760a0dc1419828320505e160b814168281f050360a05c140980d6f01ad60359c06b180c6f018d60319c063181c5f038b60715c0e2980b6f016d602d9c05b181b5f036b606d5c0da9e434fc669d88d3425a384b450968612d08053780a6e014d6029a8053380a66014c6029880d2f81a5e034b6069680d2b81a56034a606948252384a460948a128fc251f04a3d012de025ac04b380963032be0656c0cab819531729e0e52c3ca3839438827e0e4edb09b839330f25e2a4b41c95839291724f844941c9183921010de021ac043380863030be0616c0c2b818531b09e0a12c3c23828433a07e0a0ec681b828330f05e160b41415828291b04f800941411828210703e0a06c940b82813 17 131071 7 127 11 2047 19 524287
def cur_42 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_42_3 (Nat.sub p 96)) (cc_42_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_42_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_42_0 p) (Nat.blt p 32)
def f_42 : Nat → Nat × Nat := unpackForestF 0xcc9ae60d40c7f834fc1a760d37024b8025031ddb536da996c4db626018deb49d5a3eac92d60940c673e4f9f21cf8e67c6b42319e1a814fe349b2c2f9613c69064eb91a3f8d19c61340a6ef74b7ba1bd939ec8d02437aa73e909e84a052f69a5390bdc84ed3426f263492da486d03d0293ab93d5c86ae39571aae9055a6aad2f5693810fcfc9a9d2f4e939f9052eb87e3f3f199f534fa5e83503e93810dca6965343292714918a29e51472fa114494ac86504e021788d28825e412711a10e9304496224310a78ad40428e213d021382d0c14940a42051d028c8082e003f 7 10
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 fullMask g_42 ep_42 104 bds_42 (dagTraceF fullMask rootStock 10 f_42) (cur_42 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 104 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 104 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 104 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_3 : treeBlockF 96 104 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 104 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
theorem nj_42_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 104 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_42_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_42_1 h1 h2)
theorem nj_42_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 104 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_1 (fun _ h1 h2 => treeBlockF_at nb_42_2 h1 h2)
theorem nj_42_3 : ∀ i, 0 ≤ i → i < 104 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 104 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := block_join nj_42_2 (fun _ h1 h2 => treeBlockF_at nb_42_3 h1 h2)
theorem nc_42 : ∀ i, 0 ≤ i → i < 104 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 104 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := nj_42_3
theorem lb_42 : LowerBin fullMask rootStock g_42 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def wg : List Gate := [⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [12, 0]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [16, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3969966080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241856 * 2 ^ 32 + 3969966080)) (12 - 1) := by
  rw [show canon fullMask (4008241856 * 2 ^ 32 + 3969966080) = g_42 by decide]
  exact lb_42

end PEqualNP.Outside.L_meta_86029

theorem PEqualNP.Outside.L_meta_86029 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 3969966080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3969966080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_86029.table2_from_lowerBin (4008241856 * 2 ^ 32 + 3969966080) 12 PEqualNP.Outside.L_meta_86029.root_lb PEqualNP.Outside.L_meta_86029.wg 17 rfl PEqualNP.Outside.L_meta_86029.wfits PEqualNP.Outside.L_meta_86029.weval
