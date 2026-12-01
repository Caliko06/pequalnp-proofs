import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123203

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

def m_0 : Nat := 0x222200002222
def s_0 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_0 : Nat := 0x200000222
def ep_0 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x222200002222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xf0f0
def s_1 : List Nat := [0x5050, 0x3030, 0xf0]
def g_1 : Nat := 0x1070
def ep_1 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_1 : ep_1 = edgePack 0xf0f0 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xff00
def s_2 : List Nat := [0x5500, 0x3300, 0xf00]
def g_2 : Nat := 0x1700
def ep_2 : Nat := 0x60000000000000012000000000000001400
theorem epk_2 : ep_2 = edgePack 0xff00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x2222222222222222
def s_3 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_3 : Nat := 0x200000222
def ep_3 : Nat := 0x22000000002000002220000000200000020000000020000020000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x2222222222222222 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xf000f000f000f0
def s_4 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_4 : Nat := 0x10005000500070
def ep_4 : Nat := 0x40002000000040000000200000000000000000000000000000000000100000000000200010005000500040
theorem epk_4 : ep_4 = edgePack 0xf000f000f000f0 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cc_4_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_4_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_4_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_4 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_4_2 (Nat.sub p 64)) (cc_4_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_4_0 p) (Nat.blt p 32)
def f_4 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 64 bds_4 (dagTraceF m_4 s_4 5 f_4) (cur_4 0) s_4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4_0 : treeBlockF 0 32 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4_1 : treeBlockF 32 64 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) = true := by decide +kernel
theorem nj_4_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_4_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_4_1 h1 h2)
theorem nc_4 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) i = true := nj_4_1
theorem lb_4 : LowerBin m_4 s_4 g_4 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xaaaa0000aaaa
def s_5 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_5 : Nat := 0x200000222
def ep_5 : Nat := 0x22000000000000000000000000200000020000000020000020000000002000002220000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaa0000aaaa g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0x333300003333
def s_6 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_6 : Nat := 0x111300001333
def ep_6 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_6 : ep_6 = edgePack 0x333300003333 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xf0f00000f0f0
def s_7 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_7 : Nat := 0x105000001070
def ep_7 : Nat := 0x2000000000000000000000004000000060000000000000000000001000000010200000105000001040
theorem epk_7 : ep_7 = edgePack 0xf0f00000f0f0 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xff000000ff00
def s_8 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_8 : Nat := 0x150000001700
def ep_8 : Nat := 0x20000000000000000000000000000000000000004000000060000001000000012000000150000001400
theorem epk_8 : ep_8 = edgePack 0xff000000ff00 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xf0f0f0f0
def s_9 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_9 : Nat := 0x10501070
def ep_9 : Nat := 0x200000000000400060000000000000000000000000100010200000000010501040
theorem epk_9 : ep_9 = edgePack 0xf0f0f0f0 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xff00ff00000000
def s_10 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_10 : Nat := 0x15005700000000
def ep_10 : Nat := 0x42000000000000000000000000000400020000000000100002000000000015005400000000
theorem epk_10 : ep_10 = edgePack 0xff00ff00000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_10_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_10_2 (Nat.sub p 64)) (cc_10_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 64 bds_10 (dagTraceF m_10 s_10 5 f_10) (cur_10 0) s_10 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 64 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) i = true := nj_10_1
theorem lb_10 : LowerBin m_10 s_10 g_10 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xffff
def s_11 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_11 : Nat := 0x1777
def ep_11 : Nat := 0x60000000000000060000000000000012220000000000001444
theorem epk_11 : ep_11 = edgePack 0xffff g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xffff00000000
def s_12 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_12 : Nat := 0x155700000000
def ep_12 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_12 : ep_12 = edgePack 0xffff00000000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_12_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_12_2 (Nat.sub p 64)) (cc_12_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 64 bds_12 (dagTraceF m_12 s_12 5 f_12) (cur_12 0) s_12 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 64 (dagTraceF m_12 s_12 5 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 64 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 64 (dagTraceF m_12 s_12 5 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 64 (dagTraceF m_12 s_12 5 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 64 (dagTraceF m_12 s_12 5 f_12) cur_12) i = true := nj_12_1
theorem lb_12 : LowerBin m_12 s_12 g_12 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xaaaaaaaaaaaaaaaa
def s_13 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_13 : Nat := 0x200000222
def ep_13 : Nat := 0x22000000002000002220000000200000020000000020000020000000002000002220000000000000000
theorem epk_13 : ep_13 = edgePack 0xaaaaaaaaaaaaaaaa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 5 f_13) (cur_13 0) s_13 5 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 5 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x3333333333333333
def s_14 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_14 : Nat := 0x1111111311111333
def ep_14 : Nat := 0x22000000002000002220000000200000020000000020000020000000000000000001111111011111000
theorem epk_14 : ep_14 = edgePack 0x3333333333333333 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_14 : ∀ b ∈ bds_14, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 5 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f0f0f0f0f0f0f0
def s_15 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_15 : Nat := 0x1010105010501070
def ep_15 : Nat := 0x40002000000040000000200000004000400060000000000000000010101000100010201010105010501040
theorem epk_15 : ep_15 = edgePack 0xf0f0f0f0f0f0f0f0 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4), (m_7, s_7, 5, g_7), (m_9, s_9, 5, g_9), (m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_7
  · exact lb_9
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28d0a3018c023008716181860210283060c08301f465b896c05a05602580160058016005801486520148052013454b08b5e01b0001 0x28441302c029441202c0192404014040481a03c008341902c018240801c02b5c1602c01824018241334e123420092e009220082e008221e45e1d45200a3e00a321c15a029560294e0294d02945021420093e009320292e039221b05e1805a170561505202846028450083e0083a00836008320382e1402d1102c0182a018260382501824038220281e0201d02844019240801402b5000a5c0a2500195c09150080500603c008340502c018240401c01924008140f45e0e45200a3e00a320295e0d1520294d0214a02946029450093e009320192a019260c05e0b05a07056030520284e0284d0083e0083a00836008320382e0182a01826038220281e0201d9e34f9334b763475334300a4f00a4b00a4700a4300a3f00a3b00a3700a330194f4e14b01947481430193f3913b019372a1330092f0092e0092b0092700923009220284f2504b028471f0430283f1003b02837010330082f0082e0082b0082700823008220281f0181b01817038130001f 14 16383 6 63 11 2047 20 1048575
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7c19f027c09919de27701d817409d007401d007401d006e19b806e01b8069159c2497924049011054400a1c28009c126048842008020 0x1f80c0281405028f0d39d9a10092e01244020b804114745e8c8a5149680d2b01a4e0349a06915592100a3e014651057a08ad401567c2a4065180ca28093e01274024d804990192e5625a020f8041901829070420a075e80d03819740300e058140a828140702206511909202824036a002971992832150050b8c4141789e009345c258b4060140a0092405048e1179ba2901a5e6c4a406935592501a460348a028f805193515e682b4c055960a90194e0329a024f8049d0093601264064b958968083e010640a0b40c128281d070320a0541c08a923801468a04e00c9a040380147c028c814af0295d052aa80548e0a5029460127c024c80c9501926050ac0a15538271804a4c08c2c108041f0083a0106c020c81c170182a0304c0e088140f2001d10080060900497009220105c020881c12008140147c028c814aea015a052ac0a55414a70d1420127c024c8149703922050bc0a17520271504a4608c0c108041f0083a0106c020c81c172202d42058060a80c1303825030480e088140f2001d 14 16383 6 63 11 2047 19 524287
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9502405900240090022c58b021c487021c082155ac560158051154403570d403404c823104b440d802c209081c2060418006000450004000 0x2e23cbc25002492d01403824b8470028d2d89c5a13405068024b804910082e01044108f2b09400924aa0500e093622eea45ae28adb915769af6c35dd669da8d34052c80a510149202904051ee923a014738c8e0051b00a3501468028c630a4b71410327b844eb009cdf138ba26c064d40c9a2c1310125c02488e8248e0410507b640eac01cd7038a806c0a0d4141a030310105c0208a911c00a345c271440e0141a01a5e034ba0695659294524a0348c028f8051901956032ab4053a08a54f14668284024f8049d0093601264064ba58968083e010640a0b40c128281d070320a0541c08b2140012480e050140a0092e01244020b8041101a5d964b4069580d2a81a4e6c484028f805190195e032bb34539f0a54c14658284024f8049d0093601264064ba58968083e01064060a41c108281d940340e066480c038160502a0a0501c08819447803006911d80c2e12405048b8522189e009346425908060140a01b5c 14 16383 6 63 11 2047 19 524287
def cc_15_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x982cc026013008c346023010063921c00e007003801810c006002c11600a825402808f147803811c00e006822441200414200004 0x845c0095c801500385c7f0507835c00a5c7d2507c15c7b1500285c7834e723420092e009220082e008229145e6b45d9235e6d35d9234e91349713426e34100a5e00a5d00a5c00a5900a559025200a51882508615e0195d0195c41159019558415283151811500092e009227e05e0285d0285c18059028557a05279051770500082e008227535c7425073150720507035c6f25000b5400b4400a34621385e1345c0385603465020651206812e671226602e640226223800a34019345b038550340092e009220082e00822 13 8191 6 63 11 2047 20 1048575
def cc_15_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9ea61a41a409869808c68c088288084251a4844423673603603603413403403212282201851800c60c00c0006000000 0x9845e6c45d9d35a9c359923566c351923469a34500a4d00a4900a4500a4100a3900a310194da0149019453e14147139381310092e009220284d9f04902845150411e0390f0310082e00822753447035400a5c9b2500195c321500285c080509923800a342e13801934040380283497018028149502c018249d45e9c45d914556a4529a356913559834e6a34d00a5900a5100a3d00a3900a3500a310193d9613901935341310092e009220283d94039028350b0310082e0082200b5c8f250821507805000b5c8e2508e45c8f35c00a5c8715c851508005c7d0508a0208a1208f34e8e349743426f3418d12e8c1228b02e890223245c0095c871500385c7c0508235c00a5c852500195c7f05c7b0508234e733420092e009220082e00822 12 4095 5 31 11 2047 20 1048575
def cc_15_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_15_5 (Nat.sub p 160)) (cc_15_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_15_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_15_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x4f9499f09202d3e522f4a45d9b4a128d5a651c4a34e97031284e654164a03901696eed39dda4bba528969d12d262497449228905d1448224113ba50872a0ee57a15283b952772a304d39dca83f9507f0a0ee179ed283d95c7b2a0ee149dc28bc34e770a002d1dc9ae39250722a0e4141522b37b5c6f4a0a915551af2a35d5469ca8d35511d3212e64244c80b994903202254470c48e1509d2a13954270bc4a1509b2d2385a270b44d1501d2a03954070aa4a154142a03601686a28e1441c2794e4f28c0252d24a7249464925a92069240c009433a8bc75148e92d1d15e4227884060e8ad1d1563f03074548e80d1db4e3b68474060049d95c5e2b8a456948acaf1595a314a062540c428159562d2785a4b0b40c159522b25a024cca11c141382609c4c11804259004e2008c400b480161001d010862317846290895a110bc320f064160885a110ac2c0b044290882d1269c24d0844160083b028bc0514808a90105e020b41094020a804050020ac080f010160201c020a40407404198001f 8 11
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 161 bds_15 (dagTraceF m_15 s_15 7 f_15) (cur_15 0) s_15 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_2 : treeBlockF 64 96 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_3 : treeBlockF 96 128 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_4 : treeBlockF 128 160 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_5 : treeBlockF 160 161 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nj_15_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_1 (fun _ h1 h2 => treeBlockF_at nb_15_2 h1 h2)
theorem nj_15_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_2 (fun _ h1 h2 => treeBlockF_at nb_15_3 h1 h2)
theorem nj_15_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_3 (fun _ h1 h2 => treeBlockF_at nb_15_4 h1 h2)
theorem nj_15_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_4 (fun _ h1 h2 => treeBlockF_at nb_15_5 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 161 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := nj_15_5
theorem lb_15 : LowerBin m_15 s_15 g_15 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff00ff00ff00ff
def s_16 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_16 : Nat := 0x15005700550077
def ep_16 : Nat := 0x40002000000042000000220000000000000000000400020000000000100002000000220015005400550044
theorem epk_16 : ep_16 = edgePack 0xff00ff00ff00ff g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 6 f_16) (cur_16 0) s_16 6 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 6 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff00ff00ff00ff00
def s_17 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_17 : Nat := 0x1500150015001700
def ep_17 : Nat := 0x20000000000000002000000000000000000040004000400060010001000100012001500150015001400
theorem epk_17 : ep_17 = edgePack 0xff00ff00ff00ff00 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_17 : ∀ b ∈ bds_17, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 5 f_17) (cur_17 0) s_17 5 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 5 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff0000ffff
def s_18 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_18 : Nat := 0x155700001777
def ep_18 : Nat := 0x22000000000000000000000004200000060000004020000060000001002000012220000155400001444
theorem epk_18 : ep_18 = edgePack 0xffff0000ffff g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 6, g_12), (m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_8, s_8, 5, g_8), (m_5, s_5, 5, g_5), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_6
  · exact lb_7
  · exact lb_8
  · exact lb_5
  · exact lb_11
  · exact lb_0
  · exact lb_1
theorem sub_18 : ∀ b ∈ bds_18, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x25c0449c8900f479e80361c6c00ba797012e005a08b2096012b825604aa095011fe92b522da40360001 0x58bc2c5d0dae9ad6436aa6b51252f0a974949c2a4915210a90434741a36a0ae8e56542aa395114969c49410ba0859042a8214410944846341f020c8d8b41c5625af1ad68d6ac4b520da70ad3494bc2a520d2506924348c2a410d1b068d5227a3939909a8e4c4525a6125042d1a158309c0842041e820e4106a08311e2f0f17436ba6b590daa9ad4604ba2a59512a8a94492bc395d24a70e524728439410c9d064d872545126042e8216410aa0851042512118d07c0832362d0715896bc6b5a35ab12d48369c3b4d491e8a8e5c46a2a3124af0e548329419490ca30e504326c19351c951049810b468560c2702108107a0839041a820c4b05808200dae2cd40b0b80850041c160d0b05808201d280e5403470393815280a5403470293825af30d6946ac4b5249a706d28368c8342152d1c958c49c2a421d1f0a8f472b4515620a70e508527c293d14970e4a452442921149002168f0ac784e04211e0f8107a583c041c820d4106408310418020b4104a081d040a82d3c169c0b4d0d279692cb4921a472d219a904347e4a3b0d1b928ccb29e294b2ca38a50c927e293b249b8a4ccd25e192b0c938a48cb09e384b2c238e10c907e383b241b8e0ccd05e182b0c138e08c503e381b3c0b8a04c369e1b4b0da386d0c949e5a4b2d251691cd48c4a43051f828f8147a494f14a59a51c5286193f0c9d864dc3266592f14959649c5246484f1c259a11c7086183f0c1d860dc3066582f1c159609c7046281f1c0d9e05c50261b4f35a586d1c96864a4f1525cc91c5487123f0d1d868dc5466494f1ca5bc51c7286d13f0c9d864dc7266292f1c958c49c5246084f042582128108e20460421820fc207c083b041b820cc1064082f04158209c1046081f040d8205c1026001f 15 32767 6 63 11 2047 17 131071
def f_18 : Nat → Nat × Nat := unpackForestF 0x515d0c8f24d431fc25d0a8ee8d429f935a5ea04d589a7134224ac49388ab114e0a4e111821f001f 5 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 21 bds_18 (dagTraceF m_18 s_18 7 f_18) (cur_18 0) s_18 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18 : treeBlockF 0 21 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 21 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 21 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := fun _ h1 h2 => treeBlockF_at nb_18 h1 h2
theorem lb_18 : LowerBin m_18 s_18 g_18 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffffffff
def s_19 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_19 : Nat := 0x15551777
def ep_19 : Nat := 0x2220000000000400060000000000400060000000000100012220000000015551444
theorem epk_19 : ep_19 = edgePack 0xffffffff g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_19 : ∀ b ∈ bds_19, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 5 f_19) (cur_19 0) s_19 5 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 5 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffffffff00000000
def s_20 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_20 : Nat := 0x1515155700000000
def ep_20 : Nat := 0x42000000000000004200000000040404020000000010101002000000001515155400000000
theorem epk_20 : ep_20 = edgePack 0xffffffff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 6, g_10)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_20 : ∀ b ∈ bds_20, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 6 f_20) (cur_20 0) s_20 6 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 6 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0x6666666666666666
def s_21 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_21 : Nat := 0x404044604440666
def ep_21 : Nat := 0x40022000000042000002220000004200400060040404020400060000000000000000000000000000000000
theorem epk_21 : ep_21 = edgePack 0x6666666666666666 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_0, s_0, 4, g_0)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_0
theorem sub_21 : ∀ b ∈ bds_21, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81eb07503a80d406907481a01cc15a32c83640ae15702b815c0ae053129814c0a2151027853c09e04f025892c092129800d0001 0x4540182c00c1c0c82000c140c0240c0100c9200b83400d2e0e92200c4a004460e03a0d8360d02e0b0220181d00c1a00c1600c1500c380985c004540805c004540783c070340585c004540493000c300385c004540304c028440185c0042400e3e132320055a005561294a121461193e0f9320112d00d2a00d2600d2500c5e0f05d0a85c0045a0045600c550045400c520a04e0904a08846068420603e0503a040360203200c2e0102d00c1e00c1dcdb4f0074b00747c9343c5a4f0064b00647c2243bf23fb923ba6a379aa3300d4f0054b0054700d4300d3f9813b00d379413300d2f8b92b00d27839238004f0044b004477c8437803f7203b698375b0335282f4982b380271b8231381f00c1b00c17008130001f 13 8191 6 63 10 1023 20 1048575
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205902b855c0ae05702a84d606a03501906c806403201900c41600b001800bc15c0ae0168245c1c18b0c5022410e10604204004 0x1e844010d1c844010537a39dc8c7695ed454b414eca509e13d704eb1136be4d5412e3e48af05e011680456b614ad04eb2136c04cac12a9846a411618447e109f03e780f5d82e030a80c2608089d01e70075b2386a8d00c34124b00c3c031300c24521100e5e039480d5e01568055603549a14e66529914662509813e5e4e971365a4c80d2e044b4045a01159604a56119503e500c80c2a030a40c26040840c160305511303a170482403490e05c03050d85c34171093432130c03c42480b84c448c101442c1700c14 13 8191 6 63 10 1023 18 262143
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x84210841f27c1e1781e0745d07059358d6054550541414c5304c12144510405003c43c0c0300c003 0x1744cb82257112b8892424aa204b0f2a061084c7a1e39071084138109a124a04248491c208a90514a682433c4e98214b0fa4064f42d72154609a204aa41e4009421320879001c 10 1023 4 15 9 511 17 131071
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9418488408408028007e17e07c17637607227206e237c3412e32c12a12622032001c21a11621030e10e0083061060003 0xee091fd1d3f2367c074ec0d9d0173902964044c2085f0983d83c77020ee491e5203c13476040014f1d01839230008791ed7803ad007568e6a518d3a2da543b46866850a92a0d2338a3e3a47b044f8069e80d3c2f272034d60499401317d260f4129d4233983e3e07ae60b9c414b10225f042a2110889828044018489e0d13812361204d068d64d13022004144b088d20d128123392049068cc4d150222a81447068c84c118223183c45068c28c110223003c 12 4095 5 31 10 1023 19 524287
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c0370ee0dc191720621bc5782d12b8540a8150224440880f11e03c0780f0145204384700830c200c00000 0x400389b05c008549a02c018245501c840340193c091304204c57044a4239a3231a214aa1146a013e9f13d71135381329e05e0085a008569d0529c04e9904a980469704296036710359502e0182a018260a0229401e3801d923489134490148019448d1380193400c588a4500194c891408804c84234790247f130842407e120780340913c7223c0193c7403c 11 2047 5 31 11 2047 20 1048575
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a41a029089009009008c259a5615605225205205015004e14c14c04a14a04a04624604220bc081080061041021001 0x94092f49024834c225d8248b001edc03abf06d7c0d69c175e022b80680105324a6db94ad128d9e516989f32932ce0bc01168022b65852ca09d92137201f6383dc60792e0eb101b61835bb0687e0cae81700c2a0184c1a08ae40f5b81d4146968102a41e20a3888098f209002a254a44882694e0d1ec125ab4ab368d64978032d00656b14a56093abd2557246ad485288f8f11e80d2dac25203494b490d585eaa0a55013a98215003a9f072e60d8f018b98269604a540788c0900c2440028d21318c1230034 12 4095 5 31 10 1023 19 524287
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41b8b706a2d41a8340e23c41806f0a7c4c0889101e23c0780f01a2340588b01412804844282304000400000 0x57244790245734078024d912400b5800b48d824800a4c0084ce045e00c5a00c56df452d434eb934dde24daf24987245dd241dc23ddb2350194d3314901945da141d705ed6052d504eca04dd503ed4039d1032cf031a102a750262b01e24012d204cbf024d004cbe034cd03ccc03400844c003484034670200193cc513055030a702c66020c004c4103cb801cbd020 11 2047 5 31 11 2047 20 1048575
def cc_21_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01c00c00be1b6483a8208208018007c27a17817804984804614414214204204204014004003c209a080080080004000 0x4386c040034f3ec98004306b041fe57402ad0055600aabdc52b58a35513e6a264034a806930045eff0bbfc13ba8257e846cb085f80fa741d7d0365b064030b8061500c260184401078020ea1344f5081520b109264404cf86bc01d6803ab7bb52e569d92d37d926fa2458c47be68e7c91ad6a3101a7be24e4069a98931ed095d8127542364841d506dd20d6a0173402200829a40d340222002841079080d3bcaf77152ed29dd853750a2db942a2274f44d8b09712922eb0bc01168022b75052e908da8117a01f4c83ae706cac0cb981700c2a0184c2408b940f5b81de3491c491384a400d44 12 4095 5 31 10 1023 19 524287
def cc_21_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20710360bb00d806c0358345aa00d002687301960cb025812819404a025011848a0c5021848e04602204f087803c01d040b8001 0x11f15c004aa4404b23c0311d01400c9c002d68016ad2734a929a30068f80347a01a3585119006578012b40095600ca948053a382951b1468d0a10064d80326a0192e85096a900e4de0622f01d8c80cc6005414022019340062c0069322a0811012400d1c4405021c2b8009548680c430050012480193004890002d68016ad1634a8a1a3006978034a401a4e899210068f61447401a3600d1a806578012b40095600ca944853a222950f146858a10064f80327a0192e85096a8c0e4dc06201829130108b4076120330801502008b640d20c471052346c0220020d0010b800c5e7fa2eb80d3608693033457b9a0a3c936044930124558920806574012aa0194d00ca4806514032820085a0042c802159fe0a20084600422bbc0e9ae06cab02e368110060680302c00854 13 8191 6 63 11 2047 21 2097151
def cc_21_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0ba0b43b40b40b40b40b40ac47d87c07c07c07c04d84c04c04c04634414404401581401400c40a10a00a0081004000 0x13a14c9c89e1004b27447b3923a9c11b4dc8d68669b4134aa59a3524d16904bc00a5a0052b51494a8849d4324da111f5048f40325b4012900c92c2c4855a05b3f02a9f014cf40a27804d3b0259b0120fc084018b400c5600d2f0069480349c01a4d00d22cac908032bc0095a004ab0065480328c019459a09f4704ea6626d1113200c974ac4b46603b320199880a848046202612e03c96818002490018b400c5600d26cac9280348c01a4500d1f44c8c8032bc0095a004ab0065480329c0194d9789f4684ea5826d0b13200c974ac4b46203b2a0199480a834044018b00194c9209e4981024404922134921220068d24607121034 12 4095 5 31 11 2047 21 2097151
def cc_21_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e2c7023811c08e0470238108584042021010808404201e8ae446630ba058024212007083801c00e005082800c20600108080001 0xb022c57d140032995804ca882056d162b48a05534cac826560102a88b153450a90a654450110098f514c5a09e15c11108069261298a890bd40f49006ab402d5e012db9178018b56c4590062c00315ad68a56a451b4a2858cd3a8469b6625eb292959093a8849b6423eb191cd2c8ca924636114e00ca68065323829201945af0a1574506b8281251298a090d5c13aac09b5504c4c824a1c116a00854f041a70203d00f5b606ab302d41812d30932700494a24c9b81251c0a28c04800a449d0120028d27204879024 13 8191 6 63 11 2047 21 2097151
def cc_21_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8168007e17c17a17a07a06e66a26a068168035a3403403402a52a02052001651601601411020e10c10a10a0005000000 0x3066bc00b5a005ab608d4aec69d4334dbd9255e8926c848d43241b211b5dc8d40327b8113900c9ac684c5ec09adc0454601ee000e6fe06a970310051a5308d29448800c58b6a28006532202808804c2a8201000a0f20484103cbe9af5f0d4af669d7a34db19a2d04d0af24bc00a5a0052b5e094aee48d63245bb11f5048f64e2731613100c96dd44a40324b111215a81ea140d55e05b74029b9812958086da8b97114800ca25c0122de0896d35c00cae580542b60b954050005ae588572be2a15a05ca98285a009001691672480062c0029300149801c58b1228440d32b209952040 12 4095 5 31 11 2047 21 2097151
def cc_21_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00d00d00a94a61a60a60a60a609c59c09c07167006e16646606606603b6381361341321320320038020020020001000 0x62f669174016b400b59005ab668d440168c00b45b7126e7c9273c48b7824100ca68065240328a0194170026e741273808aea041005aa5b4d400327998130cb81e6580c3348ba00c5a0062b003154016bd9a35d005a7002d34014b38a251c111ee648e72a46b4523100c9e8064e40326a019317b81ee500e72606acb031b409a59c9100146991038c801a00317b128bb6e34dc79a4e38d170468200a5a0052c80295b124a200a4600522df48eacc46c0194d00ca4806514032828f04dc6824e301153a0836d2440052a0028e2da8a000c59c5228e24d74016b400b56005aadf0d2aca68c00a5ec492ee2093af049587246a29210028f80147a0192d00c9480649403242b102dc3014e14094b60424204c 12 4095 5 31 11 2047 21 2097151
def cc_21_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_13 (Nat.sub p 416)) (cc_21_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_21_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_21_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_21_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_21_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_21_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_21_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xce249ce245ce049ce04500b4fc9b5dc9a39cb130cb03ccb030c9a35c9839c983500b43c8038c8034c6349c6345c6049c604500a4fc2c51c2a5dc2a4ec2a46c2829c282500a43bfb5ebfb52bf939bf839bf83500a3fb9b5eb9b52b9b4eb9b4db9a5eb9a52b9a46b9a3eb9929b9829b982500a3bb7948b7848b7844a745eb6b5ca7459a7452a7451a7450b4024b3a48a725ea7252a723ea7239b1450a714eafc58afc50a7142a7141a7140ac458ac450ac04cac040a704ea704da704ca8c58a8c50a894ca8940a7042a7041a704000a37a624c9b346a524c9b3459b25ea3028a30249b2529b24e9b24d9b23e9b23d9b1299b02a9b0299b0289b0269b0259ba3d9ba3a9ba369ba359b02400a339893e9893698819988150093b9493e9683c96830949369492d9481994815009338c34a930408c34690a449083891134908348c14e8e95c8e8188e8148c14a8c1468c1428c0198c0150092b8434a8a84084346842428414e8414a88140841468615c8601886014841428412d84019840150092382a3882a3480b4980b4580a4980a450084f7d05d7d04e7d0467d03e7d9307d0360084378b5e78b5278a4d7a84078a4578a3978a35789390083f7295e729527294e7294d7285e72852728467283e728367282e7281e0083b70a4870a44709486a45e6a4526a24d6a2416a23d6a2356a1416c9246c2486a05e6a0526a03e6a039008376904c5b9466804c5b9455b85e6603c660345b8525b84e5b84d5b83e5b83d5b83c629305b8365b8355e12e5e1225e03d5e0365e0355e9205e0225b8345b82e5b81e5c0345b81d008335334a5a040533465325e532525324e5324a5324653242531295305e5305254a445304e53834530420082f4a2394a2314a14a4a1464a13e4a13d4a05e4a0524a04e4d05c4d02c4a04a4a0464a0424a0364a02e4a01e0082b48348483444814838b5e38b524693838b4e38b4a44450441404404c38b4638b4238a4a4224038a463893e38932389313f23a3f236389303d9303d83c3884a3b2403b1343b9243b020388463a0303882e3923038829008271c2391c2311c15e36120359341c152348341c14e33920331341c142319303183c1c136302303003c1c1351c05e2e04c2e0441c0521c04e1c04d1c04c2b8441c04a2a0402a0301c0461c04522129221212204e2701026824220422203e250102482422032238202202622920220251c0442004c2003c2001c1c0421c03e1e8441c03d1c02e1c01e1c8441c01d008231aa381aa341414e1414a14146141421413e1413a14136141321404a140461403e14844140320081f012320114a011460113e102301092010144011320105d0b1220b03a0b0360b02e0b9200c0100b8340b0220105c0104e0985c0104a010460705c0703c07034010420103e0585c0103a04930010360285c0284c02844010320185c0102d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 416 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_6 : treeBlockF 192 224 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_7 : treeBlockF 224 256 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_8 : treeBlockF 256 288 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_9 : treeBlockF 288 320 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_10 : treeBlockF 320 352 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_11 : treeBlockF 352 384 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_12 : treeBlockF 384 416 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nj_21_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_5 (fun _ h1 h2 => treeBlockF_at nb_21_6 h1 h2)
theorem nj_21_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_6 (fun _ h1 h2 => treeBlockF_at nb_21_7 h1 h2)
theorem nj_21_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_7 (fun _ h1 h2 => treeBlockF_at nb_21_8 h1 h2)
theorem nj_21_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_8 (fun _ h1 h2 => treeBlockF_at nb_21_9 h1 h2)
theorem nj_21_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_9 (fun _ h1 h2 => treeBlockF_at nb_21_10 h1 h2)
theorem nj_21_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_10 (fun _ h1 h2 => treeBlockF_at nb_21_11 h1 h2)
theorem nj_21_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_11 (fun _ h1 h2 => treeBlockF_at nb_21_12 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 416 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := nj_21_12
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xaa55aa55aa55aa55
def s_22 : List Nat := [0x55005500550055, 0x2211221122112211, 0xa050a050a050a05, 0xaa550000aa55, 0xaa55aa55]
def g_22 : Nat := 0x15005500550255
def ep_22 : Nat := 0x40020000000040000002000000000000000000000400000000020000100000000002000000000000000000
theorem epk_22 : ep_22 = edgePack 0xaa55aa55aa55aa55 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xaa55aa55aa55aa55 &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd406a03387807c006003001800c006002d0d680b405a02d01584ac05602909480a4052029013849c04e0270138094229840d0001 0x7d2000f23001d04004ad60091a8011b480226800424c00801800e01401a0b80321500602600b84401605802a07004cae0091540112980205100392a006a4400424800609002c2e005054009098010110018aa0029440042480060502152d041a560804940fc9181f11f03c2320742b40e25581b4a503514606827c0c84c80309680112a06224c0c049413c9202385e0420b40821580f02901a04e02f09405c1180a42101403e0260740360d80501900782e00c05a00e0780080ed1cb4fa16697402d1e741a1cdca4f99e4972d691e49921c8423f8e64771488de13d19c1194f7e7296f8e51de2ca1ba593f6f9276d904dd9cc99b2512f61d256b7649d51491a8684f4c509694011d17c21a0883f3b10766f60dcc841997c02f2cb0564cc09c7b4118b801f0df03611005c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8c1aba1a0a0a0a0a0926d686868684c48413938311b18181110090801000000 0x1f14480951f9547a491b8146e931b02876d71d354724e1c0386a051985c64151882c600715934564d159345a91161445449139243e050f014 8 255 3 7 10 1023 18 262143
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ca61982428c6308c23080e00801e2781e0708ee344d0340d0340d02c86518060180600902004401 0x2f93492051f030b8511b01456082c144ae4d0e814aa132a03ca45128934bc52ae946b64ead136b24bab12290139e8426a0f950324e0a8e026a607a801d940525238920e273489ad1261489612240148c1322844880b2181c7c511f144 10 1023 4 15 10 1023 18 262143
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4f0e2e0e0e0c4c0c0c0a4a0a084808080646060444032303030141009080100 0xb45138138fe1316830b24b3e824f6953d244f24910824ee953b144ea4925814ba5539948e4171f840e09137954dc491c014b45136138d61316030b24b34824ce5533144ca4910014c60b3082c 8 255 3 7 10 1023 18 262143
def cc_22_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x88044022011008023f05f80fc07623b01c84e407203901c80d446a03501888c406202d1064230018008104001040800400008000 0x9e6b93a4e270204d8382b0213291260a64b82c2a0212a0b09c0849b5092681224c240184705c8d098060b0100e4585c8a098060b0100e6d25ed74b5ac95b55296824ecd4959891b2d216523ec9475848daf5195c95eb62a56453abca15693aa826d124b81c96d185e9f0a53413a58214a03a8f06d180b83c16c601e89032c40498008a781087488e65521892260245d2a8ee522102e20040824a8d851204921c824 13 8191 6 63 10 1023 19 524287
def cc_22_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0c3e1108843b1c2e06230180c052265307c3c1a8d068341a0984824120902c108804004 0x2b810c12b980552fca65f144aa248ac082440a5e348bb29142142e8241f010b84a96e4b2942e1e810b56b9684e26020598382b02162912c0964e04c2a0215c4b09c0856350ab681544c2a41853b48a62914a14290241f010a24a94257280161e810 9 511 3 7 10 1023 19 524287
def cc_22_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8844221107a3c1d2c555aa150a8542a118884097486401c8e070381c0e07038070200200 0x379a46eb44dc289b61117c086c94cd828976491781053014b82814410174086a35cd36a9a44d3441a2e010cf2b99c552d0922d8209d029624c264182d0105902190d631da863348c5681884f30c1e2c010 9 511 3 7 10 1023 19 524287
def cc_22_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x92049024811c28e047023811c08e0440e2011008413a21d00e806c23505a80d406a0350180abc15e02f01780bc0542a905402028 0x7ea4c7e0287c2407ba307b0207a04c7983c7f84e7f0427d83e7d0327c82a7a8267901e028127805c778540484c1c01c0a8287605c758547504c748441001c6213c7305c728547204c71844550240201002124b6a5ab6256b4a4ab4246b3a3eb1a32b015eaf152ad94eac942ac13aaa136a892ea712d4492501122a605ea585d9d05c9b85a9a8569a05591854900528f04e8d84d8504c8384a828468104578844770427683e7403a738367103270826448257001e0101d 13 8191 6 63 10 1023 20 1048575
def cc_22_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x88e20881e4781e0709c0701c0689a0681a0681a05cd705c152360d03409424063180600902008002 0x8a1488f944691348e85c8e05404044450248d1348c8148b1448a81488944881348781486944861348c14a8b9468a13a899368912e871228581d450158485c84054040445a024180407d83c830308205c818540484c0281c80a3880038 10 1023 4 15 10 1023 20 1048575
def cc_22_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8ea0a828282200801c47019355150541324c1304c1124411044110440e3380e0308481004001000 0xa0944a01349f8149e9449e134a414aa3946a213aa1936a112e9f1229d81d45815050549c84c9c0445d824218509884c9b0400585c8e04c818440301c99a389903897a4c970289524094a30940209304c9283c9884e980429683e960329582a938269201e030120585c9104c908442581c 10 1023 4 15 10 1023 20 1048575
def cc_22_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe66eb5585c0592973a95469dcda6529524822e9608624100802410080400400000000000 0xafa549b1547f14421814978447e834970447e034aeb5cae138968547d84435834ad244961548314418014959547c9440a8147c04495024948447b824940447b034abb50ab340aa930938547a8443483c930447a0349284479834a995ca914c9205479044318149e84c8683c9e04c8603ca8254a7a449d85c8584c30824a4158a69546e144050548e84c8204445824a5134a4814a3144a2814 9 511 3 7 10 1023 20 1048575
def cc_22_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xde06c0f487983cc06603205900c80620b101880c015a19950c025c129152888c24211c14c0854326111087842460e1050800a000 0xbf85cbf04c61824bd044bb834ba014bc844bb034b9814bd04cbc83cbb84cbb03cba04cb983cbe15cbd94cbc054ba844b90244a814f525ef4a52f324ef2a42f223af0236ef95eef15dee15cec95aeb956eb155e4154e2952e214ee094ddf94cde14add146db945d4944d3142d293ed013acf936cd1327012e0612dc885ac6856c204ac0046be83eb8832a882aa702946026060214601670815a504c8d03ca484c8c83cb7a44b7124a405c8c04c5b824af9406e05ca684c8b83ca304c8b03ca284c8a83cb5a54b5124a205c8a04c58024ad130a185c6904c8f83ca105c8904c62024a084c8883ca004c8803c9f84c8783cb3254b2a44b21249f05c8704c5702499844808349904480034b1348b094898854390447f834 13 8191 6 63 10 1023 20 1048575
def cc_22_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c4e271388ac09e4f078389c0e0692b550a854230f46a341a0b4582c1284a20100800800 0x19e5733aaa6714ccda88910532e1a65014cb069930532e266583cca099930f332ae6614cca88992091400a641406d8b98f1331c1e62844c3829891130c0a6284cc4879871330c1e6315cc5a99881530a1225c14c1a6182171a2266043c 9 511 3 7 9 511 19 524287
def cc_22_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x942508521078de0781a4681a060980601805896058160581604ccb82c0b01d061180601806005401 0xdf15cde954081444e81418940d813cdd930dc95cdc1540894c0692cdb238da838d924cd8828d6a40d6230d5820da14ed9942d813ed7932d712ad5126a781906811d415cd39540894c1c92c0b128d215cd1954d114cd09441092c6183c 10 1023 4 15 10 1023 20 1048575
def cc_22_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5350b62d0b4294a4263892208820280200801e2781e0781e0781b34e1304c0f430cc03008420008 0x9154e194cdc94447014cc84aee846c603ac1036bf82ebe022a981a4701609154ed94ced1445301422150e994cec1400995ce114cdc1440712ceaa38ea038e8a4ce8028e6240e5a30e5020e994ee9142e793ee7132e692ae4926a8019070110995ce394ce31442612cc5848c084468834e195ce11540814446814cc04ac7046c583ae0036bf02ebd822a901a46816 10 1023 4 15 10 1023 20 1048575
def cc_22_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0630b1818c0c60610b081840c205e0ef01588ac05602b01580a422c99504a024629f10e846c22c29210786342161090818c003 0xffa387f81c3f6931fa050fba407d91803a081fd09cfe0427e41f3f00c9ef054fa8265c80f3e8049f10a8f80447bc12006052622bd30952974a74b850a0d27af713a95c9b4aa4d57125c321229502f4a6176520b92605a9242b4901563b0a91a0528cc274601362f0991484a8982344611616089078428381f41a0f60c05d0382d818161c40aa0504d000257cc12028089f203cf701d754a236c4d1d4288da9347b1a43a655084288da1347ac243b0951b3488221246402a3a2511b2268e81446c49a3d0d71cf2a8d81441fc9a3ce0e1ce4a8dda440c492306111cd4a8d72440589235a511cc248e59446b092394511ab268f1b50789a0392551aa2883e93c784183321618f0a86d844 13 8191 6 63 10 1023 21 2097151
def cc_22_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8822080a0080200801d3561505415054150540f63c0e1380e0380e03809524063180601806001800 0x21e4990e828869204328c2180411004e87c214380fa1b064f802a85c132ea078660250a85c8502a42613212059088248400e0060d20b0b90505482426410110aa048100205c80e0ca042040b9018548082640211016058f781c 10 1023 4 15 10 1023 21 2097151
def cc_22_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x982608cdb86c1b06c1b06c1b05595054150415004010040100400b52c0b020c80200260802000800 0x23f4811f2308f41048a13a440852083e900193e20aa3c04cbc01e19c09474172390991c0448dc1646c092350391905c8c42a45811209059010248b82e45a1522c0891582c8a8124501021c079138308942e448152130990402c804123e00722247110838 10 1023 4 15 10 1023 21 2097151
def cc_22_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc859a892b89bedf0c7602e5709548241209048240da683414c4c20100482010080080000 0x2606b92f9389042a4381125e068fc8149002a44e111f8049140148682247e091f70291f044864123ec0523d0890c0340740a4b6d425a6812c9308f02a42e11258078fa8149581e4a2152320991284482c16408092510a92804c93c2249c0b24d04925850914264941023a0b91884c890224140b203048f881c91d1c48c0e24349921028 9 511 3 7 10 1023 21 2097151
def cc_22_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xae2550a985442a2051028813839c04e02701380961c51a2811408a045020890408204101e88f012d3130c8064001430610186003 0x50494281481402309fc104f4092750293c8449d00a4f0112730293d2409e5184f0082754813a2309cc104fad427c6813d9309dc2a4ec0f272029382509bd204dc8c26d04135b509a9a00064f2690600183cb19af58ad6ac36b361358af1ab576d4ab96a35bb50ac9a7562d2aad69356348a99a354ad0aa16834fb4099d1f3e48f69a27d4c93da609e3404e4c226b49932a4898d204c2830b53f0569c4254d811a6807d0703d9a0174ce0a6570452a8215500d11e05a47089110347fc0a48c11221068ff014995a44c8522450a9318448801a3fa0524a0a90f8447f012496052430890f0347ec0a4841121d068fd014 13 8191 6 63 10 1023 21 2097151
def cc_22_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0280a02808d6308c2308c2308c1d668da04a102388c2300c030093240902409018c060000000000 0xa79ac53ad429c6914db400849e52ed62966a14ab48a51a01884f269078aa828240121220528d0953f8469ec1d4da0da6905d2c8225540d52205a8c08943814a2c1250c0528a06942814a31205168c28a04143a40a191850a0828f6a147340a34985121128807942014 10 1023 4 15 10 1023 21 2097151
def cc_22_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0380c9af3bc296a42188421084210715c0701c0701755c1705c1705c170458e3380e03808620008 0xae9172c135cb00d42bf15caf8542bd05ca3c16281054a08092af458a8d142ba24ca74532961409ac1327d04a9c011a6b03e96c0ca8f02aae00995701a24c05ab635cad4d52ae34cad04e2b3134ac1162af450ab89329c14ca54502ab458aa9142a234caa4532a8140a9c1327c0489b81126f024a91162a3450a889329b14ca505026a04ca3812a800469a80fa5a0329f00aaa002655806892016 10 1023 4 15 11 2047 22 4194303
def cc_22_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008007657607607607606c56c06c06a15e65e05e05e05e054554048615a1401401401400a50a00a0005000000000000 0xb80d72df354b784e2dd1348400e2db05cb68152d902cb600922801cb54512ba358b10d42a2348ab8d00c413c0844c2d215cb44552d014cb3c510150188e81725105484c1322c0440580b0aa024bd456af4156bc452af0146bbc4faee13d99c4d5ee1325604a894126ba417ae405ab8c15ae1052b7013ad704ab5811ad4042b4c0da67035b380b8e802ab3409826022b30079ee01db11172ca348b24d12c8148b1c512b0458a91142c424ca7853297140 12 4095 5 31 11 2047 22 4194303
def cc_22_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85b0360663cc18897d2e05c0a0d2124048078cd11812c2580b01602c0314600c01803001282004000400000 0xbfd2c510092fd6b953934bf01c5f4922760499025ec7d2d63495b154a58a24ec4d2561c91b094856623e8351e9944b7082538192566890e0017afe0a57d84ebe4215de0eaee0733403683418cd009ad304abe81e1a0095ee112f60491a81498c2e5c4102f30a9790248400a4bc132d50612c0249581a5dad22ec68975948ba8a246a122e809973844b98165ca0924b03971154 11 2047 5 31 10 1023 21 2097151
def cc_22_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8e8e8e8c5c0c0c0c09d9891909090906d686868684540404040401d18180300 0x31e35cc74d431c15cc6c542bd05cc6493318244c5c4a316124a08092fa040c4916311450c405330f140a9c1330d25cc309530b128c284926f024c1cd6306350c14d230434030c0f302348af451301048 8 255 3 7 11 2047 22 4194303
def cc_22_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1c6023010848404201f08f807c03d05e80f017803c01c86c87620b101880bc2542aa01500a804c226013009804420184080001 0x342454d045533f144cf4d733c3540e44e0d2134ce915339244c9051003044cc811331034cc890219230cc408336358cd4d42ae340cd04f333130cc011228030cb00d32c04c3cc0f32e15ccb45501114ccac11030018ca0173270540c40b0b4024c9455324144c8c49003014de116b76456dd0d2770341db49376b245d9c56b64156ce05372214ad8851b60145d44512f913e9704c95912a25849b4905ed1016b43056cf814b3b04ece01373703eb500eb2f03683c0cb2a02e3b80ab290260a408b2601ec88076ff050 13 8191 6 63 11 2047 22 4194303
def cc_22_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ca61982608ce3084a10841f27c1f0748fe3c0e1380e0380e0308751c0701c0700d0300841104001 0x1af934d301a6800c35c489ad924864126b2d10f3069aba4cd58146a8d1353269af34ad75a35f48e75a463ac13d2649ae9413b3f085aa83ed481edaa0ab3004d9581e0b0096960d34c471a5838d41a469e5234e289a6848d281a69013347059a3024d140e68051340689a0344 10 1023 4 15 10 1023 21 2097151
def cc_22_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045020888214002000e087003021800b045802c016009084802400e107002841400a005001840c006001080800208100002000 0x37e05c00c1337d02cc90073ac45eea516ba8456e9d14ba335ee80d4b7c34ec98d379f24dc4c926a6245e689079823de508d79114d6f0524cc145e405078d139e2c4c78605ee0814b7f04ecec1377f03edf00e762032d800c751030bc00aa6c0266000786a012de891366154de451350044d745536a148ddc17342040be84f375034dccd5372234dc44d2ae034dbd1536e144260490110442645115a128db01302d020da915369144da04934d014d74d5366348d9417341040d8c1336104c 13 8191 6 63 11 2047 22 4194303
def cc_22_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8526914187c21f4f87c3e1b8d868ab550a854231106c341a0d068261048040120804004 0xd700c35b030e789739d2548b09139c128e6c4935a0409bc0939934cb540c3974508b0d0396140e5410359030e4cd7392354020d13580403440d38f15c0205306c020e38060b1244e305318302c0b00438a348e2494388248e1c12340030e151538435ce0c1333f030e049700324cc908f380028 9 511 3 7 11 2047 22 4194303
def cc_22_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e1cf027812c49604b02485240920470a380fc87c096a0b005802c016009084802208c1448624012009004801440808400008000 0x1c01018501c0dc020ef4171de02a03102c646038ee88e1dc81c3b624c06c050ee0139db8213b503e646064bc80a93901318501e768024c905120722d40d456818693020d0602926c042458022bcffc549fe0a73f914d6f828ac885097889d27113630825c1b4489fb82f3f605d7ca0b8f88169f002b3df0557ae0a8f50149e982337c0457a407cb5c0e9e881b22903279e05cf300b5df81610702a77c04ceec095d981202f02276403cc88075d81a23af14875c288eb4111af8183a6344756270ea84d1af02038a034744680e14101ae8183a634874a290e10141d20243400307448a8e84d31c482e33f030 13 8191 6 63 11 2047 23 8388607
def cc_22_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0a4a90a42909c9f87c1f06d1a1645816015354150451103c8f03c0f03c0c3300c0288a020808 0x7bc8e3dd071ed24cf64147b813bdb085ec03ec94195e60aa7704cc401e1bc09650173d6059ea824d340e6480c21005151348f09267a091010289e705cf342a6fa110b4048db134f2c1a78e911ac249e3024f11a27860d3c168886134f29a5792d1bc8473e2a31f089eb5e4d7c007bbe835 10 1023 4 15 10 1023 21 2097151
def cc_22_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xccb12b16a2a0a358c203711c0701a2681a0681a0681735c17054950541504c8b82c0b01d07010c04 0x3da044ed8053d90440d8053fe35cff44e3d8054d8c0d3b5014fa0133c102cf9c1310c03cfed153fa244f9817361044f000b3f3358fe0d53b0344c9c1537e044f380b3bd024fd44d3f4034fc0913ef124fb8093ec344fac0d3e8344f9c4d3f334afc8d1bf1239fb48c7ea13dfa44d7e603ddf80d727054e98113e402cf8c09345050f70133e1040ca0173cd02cef00932501c 10 1023 4 15 11 2047 22 4194303
def cc_22_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xda16b0b581ac0d2169034819c2c42e203101880bc236a1a04c825a2a9113069024412008d0c6022c111146882c21210414200004 0x10700d20c80a41b0348300290709320d81441924c830051078d720e89c41a04470606905c0520a9a03ad25c82849904c0a22e22f45b4528b46bd164d762b9ae45435a8a46ad144d56261aa44935276469cce0d3623926c3f24556447b0f88e61e91ab0923186e2930d45046809ec3213a8622730bc4e21609b42a13583e2686984c60b02d4120567f8094fe4125bf8233380416fe06cf4c0d57d81725d0222b6034268059fa8261b603c7e8098f2c0720812240f1447e60b8e84111e50164001407600b8fe0131e48163f105c544068f200b1f80263c702c7de0986b00b1f70263c601c8166a90288d20489a3ed05c732068f140b1f60263c402c7d6098f0c07203a2a4061447d40b8e30111e10160701207d20b8040131e80163de044774028f74111dc80a403348804290f70151b28223b80148008a8f84551db892345014 13 8191 6 63 11 2047 23 8388607
def cc_22_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4741c8b20c0b00b8a95a425494250851e37816858160491203ccf0348d0340d02c8b02c0b020c08 0x1099262a704c8762990e40621d9a24261348726890944d21e22a4242448742b8db05121c00c4364548564880245104e01243435c8666a83484d1c001a15c0281360482740520e8254130467fa074e000d97e01725f0222b80350c005a1712e42d254072498ce48f0049a04241388562604688e21481c42614c84a031088d008811842103085049d09c90a1211f11323284625b080495fd014b39021 10 1023 4 15 11 2047 23 8388607
def cc_22_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a50c9f2ba46e6cd1982b8560ac13a270486811002003c4780b41602c0490900f31a4340518a010420031006 0x1140d108d09a44f344852269138d51bb9a245e14885026917412229a2a34834484e2890541520f02c41405475a088cf0d521a09c42e13470206907812a2c0233fe03a70206cbf40b93001115d01a13c02ccf0d522b09c455134714068d20d42271a645334067a6b8ce8d321989c42d1348a027113c0e2271a744d34289047b1108d61e09cc361317f6072ce80c59e9ae35034c8962711284d22422a213344846289114d12110a24453408862611040c2219a21101348826890844d2232284443546ea6991085021009a440040 11 2047 4 15 11 2047 23 8388607
def cc_22_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a749124812408a244062011008413d15e80f407a03c05e00ec17603b01c06c47600b001800b82522a9012889404a02501088021 0x1228d35c29a2aff24990e483214534510a2c8204e8fe09b1d80f9a08192e202a8d804d19c0781f8093503487606881305206e0a247c4548f64a918c5500182a4770447b44991dc0a19e9ae4791388f02691d8151a281c46e0448da0888fc9023711846d0205886a11c8d22389a047013c8de2611b01512581846804424c0991a00f0098ae46a14c8d228919c1502180c34804c74c0881100b05d8124631548c42891844900180a49d45d9368ab264d664a9a8c9225d9204ab1e8576300ad48e1569182ab1f8551ff8a53821465fc27c9844c8af09509f1268fa0bd1e81763a8273d404a8e808ccf810a3981f2e103a8d606c8d00ca3301712002a8ca04c0f008a3200f46001d 13 8191 6 63 11 2047 23 8388607
def cc_22_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c3f1f0dc6c32990c8642b150a846220d86830980b258251209033180884020090402002 0x127c9524f0aa38414467a0a8e14552000a449c05c684080bfc4f24d01a49835492e4692584d16201a4944549262a82844900982a0a21542be2512441702001048f05c91a0b922c511ed0224892449102488fc092431a212604490847120c0e2409a2480144 9 511 3 7 11 2047 23 8388607
def cc_22_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9424a023091808c045062811017a3bd01d84ec07603b01b88dc06c0b115880c406202d11680a4452029012889404a02110042000 0x1939ae4c01386cc0812fc0e1d122a4bd35c82a098d040c2448204880404a24a92e89325c9224b812896e24921c141410124b545c5c4080945142599a84b21509620a12180c00522a4af34895c6892141406d82200a15c9562981cc0825500c0b82549502b86400b01f80800335c8c66992988e25281c00305c9460992880b23180e4a145e8c88bb308d762a1acba83559826a32f8d265e1a0cbb25d63e4b2af09565b128cb424d96048b2b4574ec8ac8d61559582a32a4526538a0ca405e8fa0bb29013a50824c8e0429180831f81020901f3640325e80549f8098c680f071012 13 8191 6 63 11 2047 23 8388607
def cc_22_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa055028894409e14f027813c09e04c0e6013009414a024050087a1bd01e80e447203709b80bc85c086a03001410028000000000 0x4a20549bc0993741105d8121d11449b608935c910e60924d60249a868934c112689a213d1449b469b364d166c124cd52419a429a74851668026ca20450960406480703a8084cd04c9980881100b23080e4ca23809207132413a3082141703e6d0064bd80a94201319201e99002518c5528522ed09455a106b3410d468092ed002559fa2bd3e8576508aac6015282c29cd9c5097a89d28313632225c1d048a7c82b4a10559ee09d3d8136748263e204a9d008d39c116718223440429c407cb900ea7081b24c0329be05d3700b66781613702a99c04d32c0966381204202298c03d1800764582032745498829130c512450283ad044 13 8191 6 63 11 2047 23 8388607
def cc_22_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4b85d8b42bd6e1b82b39d2709c25294250942238820280200789684ccf43c0d234058104310c003 0x13980d02480a4ff3489fc29123c1127281a4c90147d00993440b09e8264eb03c9f88a93ec9524682a4ea04c9a005918c10279a2e4f84546786a928c151d30224de02c99a0493d45127a0224452449e22493c00921d9a24ee0447d06893ac512799a6c4d3459e44933bc906768a6cec1459d409b28c115a682041a03c6d2060d201326e8164cc0248c4038d308e27301c4e504e8c40850680fa720192f702a51204c6540783b0092350285746b13489727012a012154 10 1023 4 15 11 2047 23 8388607
def cc_22_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xd246903481944ca0620f101880c016002f05780bc05e02f016c3a642ba14849c24429e10d866422e1150878c3421610614108002 0x4fe04a94a08d0080e9c381b30102e4c804458406a8f80b04c35c8f66994748e28e11a00b450a2c2914685028c09e51701828c4994540a0a09a0511240a20081458d38a39a1514239a264634484f68789acfb0398f606331917a3d22ed42359a826a2eb0d36a01a553f349a7a6914f0d1a9d1a2d363448926834d09769692aac624da584934ac9158a920d26159a482a2368536908a5520149a3c29146c51a8c8a2d0e14438a2833f416a7d02cca40568f40a329011a7c822c0103a70c06cc000b93101116001a14602c7441327a81e4f403c9b6039430952858aa4bd0549e60993680b1b50a033c05c9f00993640b27902e2ba0349b00591141326b8164f104c3980593c01326b00e507354a0c4694144d27782e4b50349aa0590ec1326a0164ee03c9a603940d152810aa4a80549da0993480b03b89001205c9d80993800b1a601a4ca014 13 8191 6 63 11 2047 23 8388607
def cc_22_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x860ee1ba370686d01a0322550a8139a52446881012003c4618b89612844889010216a2c03a0700e00d001800 0x13fc12a5302340303aa7c06cc080b93281116201a14e02cd40d723e1a6522138a38268ca11429b9a453b340a722714e00e29b9a73f2342a6a47b4c88d69509cd251319f80731f00c51d22a535354a242a8fc0d12888a23f0340a622614bc0c2989a2141144a5e6894405124d22e533350a646894c0542878a252e0504744b8af4171f60a65280187d8689460512941a2517144a548a9458952488aa52914ca4e0314951528d12a00b15414a04948cd22911a20dc14494a0885840a0520120a6014 11 2047 4 15 11 2047 23 8388607
def cc_22_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xae25702b815c0ae05216901480a405202901480983490e4811c28e047022851408a0450228108374414989044021628710188003 0x1580552af8a2003124a94029574572ae0aa55b14cab4288244052ab02e555054aa809954c112a501601501c0422405900a03c81055023850a07153493139814549240a90460074082a78a754e142a9827d52c4caa50955471262c8032a44046db92f5b6252b6449d6c490ab111ed5e23ab5846d6a88d6d48af5a815db4e2b968456acf0ab59d155b202a962454ac40a758514db082995f852abd8a3578145ad628959050ab189f56213dac225d5784b4b181487802133403b56406aac00cd57018aa402d544056a300a014011a726885185129c1a2515144a6e8a9270d528a0aa544138a860714ed151941aa513154712088ec0d12918a451d14494c08900c121c402238a034 13 8191 6 63 11 2047 23 8388607
def cc_22_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xfafc3e1c3e0702cd60b050a8140a048a412090481e678381c0e070381c02c10008000000 0xb06572c1154b02512c0018afe052be940ae24f2be130af4572bc954ad0532af92cab4062a9814aee8e2bb038ae6932b9028ade902b7230ada082ba94eae850ab893eae04caaf92aad8498b28190f4046b515cad2552b414cace4b2b3018aca05001934 9 511 4 15 10 1023 22 4194303
def cc_22_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x80da6681a060980601805896058160581332e0b02c0b02c0b02c0561405014005000000000000000 0x2d0150b34532cf940b1e572c314caf2512b012cab8062aa814b388e2cd838b30932cb828b28902c9a30b24082cd14eb3250acb13eb2a4cab012ab22498b30190f6046c795cb1c532c6944b184b2c5818b14052c395cb0c552c0944ab6062aa014 10 1023 4 15 10 1023 22 4194303
def cc_22_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xd206903090ee6701b801a86bc6562280d4009433e31b10c065432a0120c58e2c01408a0028a1400a005002801400a00014000000 0x2e114ab8251adf93ab7c4dade92eb5a488f081d3e80570c35ec2ed6b0ab59c28d6307356c1ad4b05b51c12d430234ec06d2affb49bfcd22fc346beed0af9b41be2d02e8a3eac28f6f395abc655aec94abaa51ae913eac64f6e912eba24a6d6122b54486e603eb960f6e503c1d00e461035b8a0cae2031b780c0f001d150056ce144aee4d2a8014b36512bb13450a052dd348b34552dc944aea4d2dc048a9e052cf954ae8512d0124a9c052cc144ae64d2a6814b2e512b91344e6052dab5cb2c552b8944b684d2d9838a98052ca954af8512be924a96052b7944b28492a4814b26512b7124a90052c9144ada4d00e814b60d42d7b40b22552b6144b5c4f2d6830a8e052d593cb4c552c394caf4512ae818aac052d3154b4a532d2144b46062d1014 13 8191 6 63 10 1023 22 4194303
def cc_22_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x91c82412085b79b0d86c2f170b84e245209048240da68341a0d068340f84620090402002 0x2f0240bbe8c2e0020bb8902eda303f4082f1350bc2d02ef154bba4f2df830bb4052ec250bae902eb230b7c082ea350ba6d000193cb7a0c00193cba0d62e7b50b9cd22e6b400408f2e4b58b90d42e3b48b8cd02de93c1860f0f092c15249055024b864d0ff014b80510fd014 9 511 3 7 10 1023 22 4194303
def cc_22_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2f0bc2f0bc2f0a5a63982609820680188589425014044d104411038c8620080200440880200000 0x17f5162fe2285f434cbf62997e8132fc8205e1148bac28975c492fb22c5f5450be849974c532e68265c6040bde29579051ae989f5af132bc22557c8498f100e8ab015bdc2897a8052f68925e9014bdc4817b48c2e18105ea240bd24607f8082f81a85ef340bd82897ac4f2e10185e8014bcc4a1794902f21185c1020bc0249770052ef8a25db014 10 1023 4 15 11 2047 23 8388607
def cc_22_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a057a5605605605604c54c04c04254204204204204204203663033002462401481401401401400a50a00a00a00a0005 0x64725ac8c4ad90c92b2112364123ec8047b7448d6af11963b15ec6c2b58d455b198a962e14ec522958a051b130a1625136ba226b8904baaf0969e402d15a04a6800770f80ce1e01504c0238591730e1a461b344c340918641130122c5f6450c2c499740132e482060c45cc266b9848d43088ae61005cc1e0a17c0562f28aa5e6124c028b17d5143061265d414cb9e099720102f10a55d8146ba827d6c04caf809560a1263c603a2b0057041ae607354c006998180e30281a602458c028a1800932e70265c7040 12 4095 5 31 11 2047 23 8388607
def cc_22_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c4e2711588442211076ba1d0e170381c0e05eae170b85c2552090449785c28140a05005 0x31fb48c7cd12c6148c7a1231e044c745331c944b404b31c018c6e0531a254c64d7318b54ace4e318038c5e0d31695cc58552be92cc5606315014c4e91306358c2cd42fa348c00d006183c0400c2c795cb4c552b414cb025100a8181220531185cc441531084cc401100b02c 9 511 3 7 10 1023 22 4194303
def cc_22_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a06a5d41a8321e40c05803005a3b4158ab0560ac1582b04c5334600c01231c43807008308408400800 0xcbe9732f254bae4932e828cb80932d348c225132c848cae962f5924caad72fd934ca80e329248bba49327a58c9c94326a48c989006212cce497b38a5acd895b33a52ccc93b32a4acc091b2da42c488fab123dcb057b2b152ca653b28942c824eb20139ba44dab1131ba449b129251940b728029c96094710212ce0643e011c92512c6124c90052dc95cc6850322954ace49322014b6853313930b5c492d5934 11 2047 5 31 10 1023 22 4194303
def cc_22_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xf84f80f80f80e84e02e00dc1dc0c85c804614404014004004004002c52c02c02c02c0185180141140140140140005000 0x3400ae67f1540600302740533e92a67c2440062499ec0933c02610c03ccf02699e49133b82e6760540120980c40b362a2d6c3456d82693af4d075c92d6b6256d1449b9e892b5a1236b2245d464899448fad891969b15ed2c2b5a5455b480a968d14ed1429ba244fb1309d681136ac82659f84bb3d096c3504d71608a7940b4578129a601dcea0339d005414808e57150ce06b99bcd43088ae66e05ccda0a19ac933351225e6124cd20519a0093290a0664458cc68a17ec53331026661040 12 4095 6 63 11 2047 23 8388607
def cc_22_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x9046630f5783c1e0f06a34192c1602e546a050211008032180c0592c10c80401c81c0000 0xd3c269a88d23508a469f134d3a091a701134d0a669912cd30031a5c05349122692344d24689a511534992a691244d1e6b9a38d501c01c0d1034d188a99f0910018a268b044d0c289a18902b7118683020d06269a20d63439a8600340d0a2895f44c34201e682030 9 511 3 7 11 2047 23 8388607
def cc_22_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8264982609822488220791e0745d0705c0689916419058d605814250140489204082e0802008002 0x3601aa6bf234c00269af80d35e22a6bb244d42249ae8093579aa6b8348d6e2b9a4c5035a8a66b314cd40269ac40d3490986ae244adc249ab4093559266aa028d50689a9c0d3529a210c134d60695abcd1b2911ceac231d3e29da4450b5489f6a613dc4e255a1449b5201e8b1035cf20320b40475011c69e038 10 1023 4 15 11 2047 23 8388607
def cc_22_54 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046021090808404202100f847a0bd01e80e447203901a88d406a03111880c01562ab0054228014006103000840400008000000 0x36fa28581340dbc281b741036d9a46da250db2491b60123490986d6454daa6b9b50533488986d225c0064999f08f3688146cf15c0062999f04b36700c6a5130d988b9b2d150081a20d2144d48261bd117b78a2d6f0456dde8a5bacd7b741a96cd34ecfc69bb9c93732924df8245dc4483b808f76e11aed715eda62a5b4053b468a6ed013ed9a273ad04cb59098ea3130c8425575449b6502690704919808bb241060201cb6b0312d00321f80475c12a6c7244d44289b181135792a6bc248d882b9a505032911e6c2134 13 8191 6 63 11 2047 23 8388607
def cc_22_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xa61530298144292421a10808404202100e887403809714a065002801400a004041e08f005882c01600a045002410438200004000 0x6ff238830071bf09301b0146fe14edfa285bec4fb3d89964412abb424c5a806618008f4845ae8e8add18d27a11a0f3f25ee7a4a5ce893b9b926ecd245cf448590c8eaec91b73515ee682bbc9c573920ad722156e422abc645538b0a9715146d9a28bc504fb1489d713136afc265c484bb3d096c3704d71a08a5a40a4400109bc01de1e035c380678200c701016e0002bbe805017808ef8344dee289bd81237a8226b1030ddc689ac05036d89a6f3038de4069ba8d036b0a06af130ddc691b54543768a46ec048d24261ba9153749a66da15cd22261ab84c3568186e625cdca4a9604913560a05d7124dc8051b8c093709a6627130 13 8191 6 63 11 2047 23 8388607
def cc_22_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcaf0bc2f0b4a5894250852017c5e1745d07419458d60509405014050113440f21e0701c03400c00 0x390238e3e0e38e24ce360a38f14ee3a50b8d13ecfa4cb2292abbc498b58191040474015cd424b38c018e2e0533e130ace4a2fa348cf89138895ce205536714413a0521c14c71c51004044e1a4d080834e12913841241ee093833441e60d38634ae16d1b85239e0e8c78293dd9c4d61c03d1f40d78185ce041533d82c0600701c9202d40a040820 10 1023 4 15 10 1023 22 4194303
def cc_22_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc334c4af2a968298a15841e3691a068182601806018060153541504c8b82c0b01d07010c0400000 0x1cf91539192a699124dfa049c705137e00a71b14406c029cf0d738d0aa6b5134e76071bec053950a6706018e520983cc0f39ca2a72815cd66289ce01138280c731358e6c6a9be0d133f8aa6cf144e22031c0c0539989a732034e5c489cb44939601272a344e52069cc4d2b981a372f239e56463ca04f76789ac3a03d71e06b9fc553770a2726018e4a029a645438f0a6723140d002b99f44b38800c702014 10 1023 4 15 11 2047 23 8388607
def cc_22_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xe406e13587ac0d216903091840c205d12d07680b015802c01600b00550e6909684612108e0a6042a193088843c21230708284005 0x3af9ae75e354da22683440d0f38960b3124168049d6c4d1dc80a75a14aeb228dcec4eb6889b65412eb6624479c075da00af5725ceac4a9a2c9301c11e01134080c090db8100cb11c753038e9e6805d88c3a701875234eea26850188e4e0118f5013de9a26bce00e745818f8845ef0e8a5e18d7bc29aef8335cf006b5df8d5bbe9aaf78354eea6a5c48d3b451a6f7324ded648b8108f7b511cf69235cb6463d8c56bb00ab73a14ae6e293b4051b450a0ed0136e2a26b94c4bad90914050496da0823400f7ae81d75c039eb0071d540dbaa01af4c0341dc0627980745900af3314ce1a031cc81308081e74a244e622b9ba4513a482270c018e7c481be05739b0a670b018e5e2b97d04d38500c72e14ce12031cb45338400c72c04c1ee059d14d53a211a72b15cdc2269d0c0d38380c720144dfe029c7c5120c00a741348e3c2a9adc513a00246fe014 13 8191 6 63 11 2047 23 8388607
def cc_22_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4f14c4310bcaf09e2709c2348c203789e06cdb0649905c916404f1348d02c8b0248451004001000 0xd346a1de8d33bf9a068f35cd18699d780e3ab01a77c138ef6071de8d3bbc9a177423dee046bce44e746098c070396de063a3cd73511a6777038eec069dd1152b41a2750044ee2689d3c113b89a076f130eda061dbcd13a701a76d3442ec069dc9143b81aa6c234cedc281db0103a681a56824cbf6299d9c4d3b280a76724ceb6051d94931dc81476835cecc289b504d3ad01c764014ec4681bdc973b0926759028 10 1023 4 15 11 2047 23 8388607
def cc_22_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05c06e01643b205902c034479a24d02681340922470a3811818c041160808213c11c08b8a4c42018c106001080800400008000 0x79c144b28481e708c3cc810799144c2c6a1e78d23ce9a079b154b40261e680f3cc01869a14cddc28810c0605300a795254f2848800c493c981213d04cf20079e40513c892a00b05cf1e099e38110220167c445df848abf00d67de1a8fa625df244b5ee895bdc12afaa254e7a495b4c91b2b11f5b6232f522bde98577d08a771614af4028da4050bcf89f63313af2e26d6244cbcb09779212da480bb29c154f48168b602538a03be34067c600a83c011ef8689d4c0d3bd9a2196034ef46a9b10d13c50a4789048ea4069dfd1534d1a2762154ea2089da0563b08aa6f7144d1c6a9b484d3af81c757034ed0295e1051b9e09d6d2136caa25d6d4488f400e8b5015d1c6a9b6c4d3c101c781034 13 8191 6 63 11 2047 23 8388607
def cc_22_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2f0ad2b0a86a0a46909ca709c2439024088a2088202801e2438c4300c021062180511400500000 0x1efcd53df11a616134f7a069eec573dc8ae71c144f6e089ed4912ca0927b4024f64471ec40e3d79a27ae044f586884f4513db1a6ed6345cae493ecc907d80a77ad14df4a27da4c4cb1a09579b126f5609a2e0117c880c840011d44691be0d10258240db044f508a9e54950018aa7a7054e38499e900a3d20a268f35cf4a2a9a644e3d181c7a2034 10 1023 4 15 11 2047 23 8388607
def cc_22_62 : Nat → List (Nat × Nat) := unpackCursorV4 0x90248024011c18e04605f8efc07a13d01e80f407223901c80d446a03501888c40600ab155802a11400a003081800420200004000 0xdd48a9f7cd73b10a6693130f6a281ed0102d312a7dc24cfb6489ecc542f30927da028fb2049f5d1731a0a05a6450faa6a1f50543e982800335cf2a699f448e3e801c00315cf9c299e544b3e680c7ac1300248a9f2cd63e51aa0dc154f56281f3117bcb22efe435df006b3bc0d57f19a8fe0349fbc683f749773892ce0e255fb04a3f58937e9122fcf15ef522bbf3c53be60a4fba142f70283ea8503b009f6b6132c8c25578c49be482e9370591ac0abf2014680024c900412d803220c047e312a6d5244d1e2a9f141536b12a73e248f862b9a505032b91e7c1134 13 8191 6 63 11 2047 23 8388607
def cc_22_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40d906c81640aa2520e901402a0050028014009a1cd025850c88604301f88f037803a099102a8140090420a1000800400008000 0x60c3587952547cd1547fc14c7fb1440a601452715c4aa15400a0547f814412f0447f42447f312412a0247f13441260447f734d7f63457f52497f22417f014d7cd14552704d1300457ee04c7ed04479302c04301c04c12016e0280860207ea2380490387e914e79314276413e6ba13264812a5e812616e01951f01182045d81f45581e35981a35181725e81425d7cc25579225276324e6b924264723a5e72368131567cc15581114e81014d80614c72414a8051468041458001446961427ff13e63613a7fe1365a11327fd12e79212d52605d4a905516d0290850211d901d7fa01a7f90197ef0187ec0167eb0157e80140420117b704067f4547b61506f71447e60487e504467f35c6b81407e21387e1038 13 8191 6 63 11 2047 24 16777215
def cc_22_64 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e714a1941276ce49b9325604b894aa8150094d0a2104207c8f81f03e070ce01a22503cc5a0b01242400c001 0x80c15c60c1347f501877114c7f401880b14c7f301880a04c12a02c81d35481c23480915c7d713481b0347f20186a01347ea0148031340490148193487bb1448021348180487e901472a14c7f101812604c80803c8164547b915480714c8150547f001879514080d45c81245468e3547ce1546ee1447fc0187ee01480f14480e04477124480b12480a02472a34480804480d34d77934580c24980924180714d7ce14552904d4ab0456a114076613c6bb13069a14c79412c7fb0187ed0146a023880303880214e79414276613e80113264912a5ec12616f01908701158c128 11 2047 4 15 11 2047 24 16777215
def cc_22_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21e70b207900c416203005686b20d806c01600a82510e491240920451210708080140020010008003d0da90368161090820a004 0x58f45483f35482805472e34482704472e34083b13083903083b34482604483934417a0447c145c83d35083c34483a15083805082504458f25c61115c8343488333447d01440db0441eb12c0ba1240bb02481814a7d014674013a6d813665912e5b81221eb01d4c80157a735c04b34c82f23882e23401345050205849305018a24c82b02817a3408272408260405023491dd34182a24982924182814d8251458150497a70417fd45e7a645d84c35984b3516f434d84a34a84934984734884634684434584034477534183e25d83725561824d83624983524566724181715a8141597cf1567a61517cf14681314573f13a6d713665812e5b71225010594920510da04d83204a83104983004882d04682c0458240441200411ea01d0b901580f13c7f801812f04c80e03c8222547df15480d14c8210547f70186bc24068e15c81214c7f6018 13 8191 6 63 11 2047 24 16777215
def cc_22_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xd206903481a40d20631b007800bc15e02f01780bc05b0e990b66561290920a804382190cc804481a20d005062801400808010000 0x85d15c85c15485414c21012c85b01885a0142ae24040904837104028b13885703885334021913085203085634e85534285423d8512354091392a01317430396be0318a045e89f45287834d87634a89d34689834589725e89625d89525c88f25a88c25688b25588225487b25287a24e87824d87723e87623d7421496bd14165b12d87312a87212987112886e12686d12586512456412140804937004130902d86002a85f02985e02885902685802585002420f02184334482b04484234418a0448414547c335484e13882a05484d0388454546803546da1448290546f83447d114483404882f0447411486d91446db13481914a7d114674113a84813665a12e5ba1221ec01d0bc0156a235c7a834c83303882e03468045084134884534084313884203884134e73034283f23d83c2358161397a8131503039494031 13 8191 6 63 11 2047 24 16777215
def cc_22_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0ac256942508521080600801b56c1b06c1b05592348102401004010034c58140501405001400 0x11029722012643f92887e2490fa0a21f01243ca540034890d249215012001a348754b90e895175c9243102885b0490e05721bcaa43494c5672590c20621680a300240744290d7e5017b49c436038868680adc4c219c18435b4e86a6850d28f61991aba21395f22628140e4dc818c3225c8634a90c44a218492137824 10 1023 4 15 10 1023 23 8388607
def cc_22_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4301b4ed0a8e7381e006d5b06c1b06c1b06c165581604ccd6340d02c8b02c0b02c0830200000000 0x89e24c88624486812485302488524456e12485202488424486712421902489c45088325489b24c89a14086612489904085102489425487512887012486402885d02489425489312889212489102889002488e35088834c88d34088125c87924c87412886f12486302885c02488a13888903888634088513088403088834e88734287923d8832357451396c013140b039373031 10 1023 4 15 11 2047 24 16777215
def cc_22_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xc205b1ac07600ac15602b013889c04e02701380922c90248124092049024810c6801c001f04f807c0362084c4001a18a0c20c004 0x8bf4588be4508b834c5fb14c8b304c8ac04076e24c6de2445811445771348bb0348ba34a8b93468b823989a23176e13d57013544203d3960358b64588b545022834c8b404c8b30408af4588ae4508a634c8ad14c8ac1402a704c44014c39514422c0448a91342220348a834a8a73468a623989923176c13d6dd13544003d21b0358e145e8e045a8de4598dd4588d74568d64528d44518d24508cb35a8c83568c534e87734d8c724e87a24d8c723e8c523989d2328982318c214e8c114d8c014c6291495f81458bd1428bc1418b714076b13d6dc1358b204e8b104d8b004c2d70492a60458ab0428aa0418a504043f03d39403588a2445ed12485702488924486c12428b0248882548a32448a214886b1248a104885602488d25488e24486a124855024 13 8191 6 63 11 2047 24 16777215
def cc_22_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd730cc330cc330cc2d6a8ea091a40721a2681a05cd7050ce6380e02909124054140500140000000 0x8df35c8c415c8bf1508b605c8af0508d545c8dc35c8db15c8da1508d905c8d80508d14588c94548ca3448c645c8d535c8c315c8be1508b505c8ae0508d134d8d33458c624989c24177214d6df14544604d3970458cf1448cd0448cf3405772308a90308cd3402222308bb0308d14508d034c8ba1408ce1348a80408cc0348ca3508c93408b91308a703000324c8c645000324c8b81408a60408c44588c345057d34c8b404c8ad040 10 1023 4 15 11 2047 24 16777215
def cc_22_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f83f07e0e8bd03a0740e81a96f3526a4148290520a4121640480901202403e5174280500a014001400000 0x8dc35c8fe15c8fd1508fc05c8fb0508ca2448f91288f81248f70288f60248d54588df4505fb14c57d1402a704c22804088125c8942545671285d712421002826f0248f12588f02505f42488ef02c8ee0208eb2588ea2502a22488e912c8e812090545e90445290334e90234d8c534587634290125e8ff25a8fa2568f52528f42468c52458f323e87623d7461496c114166512d8f21298ed12557e12140c04937404131302d8ec0298e70252290218df45c8e51488e41448e30488e2044 11 2047 5 31 11 2047 24 16777215
def cc_22_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc191720640c81902d2da0b41606c0580b0160272ce09c1382704e088b1008d10020028c3104104208010001 0x88034892114892014491f04891e04488e34c91c13891b13491a03891903491645491415c91315456814c91201891101490e05c90d05421304c90c02c90b02492345a92245691d35e91835a9173569153528f334e87834d90324a9022498c72468782418c72368f423577314d6e014560413d91013990f13562613144704d3980452b203d90a0399090352d40318dc2449071489060489002588d024489e23489b244900450 11 2047 5 31 11 2047 24 16777215
def cc_22_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204e0e3111808c0460230104582041020810408204101d8ce037003609b00d806c03601986ac80b305002800830010000000000 0x93f34059414093e04094234994134194024d93d24581c14960a14150604949704193b24c93a24493912893812428202492b15c93414c93314423512c9320189310142c425050505849605027a13892e03892a34023f14092904092d34992c34192b24d9282455051492b814181b0497bd04196745996645195d35d94d35a96435695f35595e25e95d25d95c24e95b24d95a24c8f524a95824695724594f24487b24294e23e94d23d81a1597bc15166712d94a12a94912994812894512694412593c12458912150405949505131502d93702a93602993502893002692f0259270242340218803449251349240348a335c916340 13 8191 6 63 11 2047 24 16777215
def cc_22_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02c4b02759c27090de6781e0709c0701c064d1844101401002d4b02c0b02c05608c200080000000 0x325495324494012492b0248ca24494c12894712493b0289340248df45095435895935095325c88024c94b12894612493a0289330249561389550388863409521409510409543498d334195324d95024581d1497bf14150704949804100323494c24c94b2445e612493902893202494015c94714c94614458c12c93801893101461625081c1587be1505e0138943038 10 1023 4 15 11 2047 24 16777215
def cc_22_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe45f02f817c0be05a16d01680b405a02d01680a83510e8813c29e04f023908664201e0cd8654622211008023431a00a0c386007 0x98134d98034597f24996124183a14d59914553004d4b204524b45c97d25c97c25097b05c97a05096d45c97635c97535097415c9731502bd05c52e15c4b115425105497014424304496f34d96e34596d24996024183814d7d314552e04d24404598c45e94e45d99d35e99c35d99b35c9183598d735599a35299935199835099134d98f34598e25e95e25d98e24e98c24996424295f24198915e98815d98715c63615960e15598415298315197e15083714d7d214597905e97805d97705c2e40592bc05597205297105196c05052d04d4b00459562445e012492e02495524494312427a02495425496a24496914894212496804892d0249592548df24494112492c02496525c88624493f12492a02495224459412492902495124493e12423f02496345096225c95024496115093d124960050928024 13 8191 6 63 11 2047 24 16777215
def cc_22_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xf75c1780700c8d78e744e094528221c407c6c99902a4502a0102200400594b01602c05805304308000800000 0x9b64599b54519b435e9b335d98c35594d3529b225698c2559b124e8ff24a9ac24688f2429ab23e94d23d81e1597c015167112d9aa1299a51255a112150805949905131f02d9a402999f02524c02188e35c98b15c98615097d05c97605098d45c8dc35c98a15c98515097c05c97505099645c99045489435499634d88734598d24996324183d14d7d514553304d4b304599514499304459834099524097004024334099324098204099745c99635098115099414496f05099204489445099034098014096e04000335c98d45000325c97f15096d0505a045c98b25c98a25097b05c97405097f45c98635c98535061115c97a05c97305083a25c7d42545a6154598144982044 11 2047 5 31 11 2047 24 16777215
def cc_22_77 : Nat → List (Nat × Nat) := unpackCursorV4 0x82082082078578045a4404403e33a23813612a62a02a02a02a02a02051461401401401401400a50a00a00a00a00a0005 0x23a05c9bf04c9be0449bd02c9bc0249ab45e95d45d9cd35d9cc3558e134d9c73499c63459153419b425a9b325998e25695d25198e2469b224583e15d7d615561814d9c11499c014563314153405d4b40552c604d9bb0499ba0452e10418d52449b81489b70489002589972449652449622548dc35c88e35061115c5a01502bd05c24b0508d54589b014c9af1409ae04c9ad04088024c8ca24458c1285e612423502828202460c2589a92489a82409a702c9a60202ba2589a32489a22409a112c9a0120 12 4095 5 31 11 2047 24 16777215
def cc_22_78 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0c01df04f807a0bd01c0ae006c13601a82d40602b0007c23c01e00c0c5042801400a005001450a005002801400a00014000000 0x9df3449e44548df35088e3409e313c9e11309e003c9de03072a14c9db0189db3449dc45468015c69a14c9da0189d90143e804c9d502c9d53449d645432805c34804c9d402c9d30249eb45d9e645a9ff4569fd4559ef4549ee35e9eb35d9ea34e9e634d9b525996625190424989f24191523d9e52399dd23587b23184b15d7de15578714d6e814577513d9d81399d713569013154105d4bc05545b04d3a004544903d9d20399d103533e0318814549cf1449ce04496a45c91634088135c9cb1389ca1349c90389c803458f15c9c514c9c41449c30189c2014 13 8191 6 63 11 2047 24 16777215
def cc_22_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82d1b42d0acab0ac292a429098e6090a408894e41100400c421080200801104004c100400100000 0x9fe35c9fc1389fb0389f91449f80448862449f61249f502472a3449f30443e83449f11449fa34e9f734d9002499f424191623d9e42359f214d6ea1459dc1396941319f004d3a20459d60393420316a11486f714434d0483ad0449e94540033549ed1549ec0546991386db13434503838a0349e94540033449e81449e70448863409e21309df0309e2344 10 1023 4 15 11 2047 24 16777215
def cc_22_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xf047803c01d04e21f1037859c87f43f01f80ec47603b01b88dc06e03605b00d415c3ae01682a0550028013828854400184080001 0xa1f34da113459b724996824184d14d7e114554304d3db0459e724c34523ca1d028a1c02435034040f04837904034c238a19038a1834e9e734240f23953e23192413d8cc1357490396c6031a3645ea3345da104559e6452a32356a10355a3134e9e634d9b625996725192324d8cb24591823da30239a2f23588f23184c15d7e01557481496c514178013da2e13aa2d139a2a138a29136a28135a2513469613154205d4be05540e04937804145403da2203aa21039a1e038a1b036a1a035a1703434403100335c9e934ca15138a1403800335c9e934ca12138a110389f63409f53409f44508942548ca244a0e128a0d124a0c028a0b0249f323068e4546f83549f2340a09058a080549f123033c4543b03549f0340a05158a04154a1045e9ea45da1335e9ee35da1334ea103499ff3429fd3419ef340a0f25d8ff2598d7255a0a2519cc24d98f24592223d8c8235a0715d7241596f0155a0615181f1497c21417471396c3131a0305d3e20593a8055a0205150904949b04140d039376031a0035c 13 8191 6 63 11 2047 24 16777215
def cc_22_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xf007803a09c43d2441a1f84f42702b609a04bc55c0ad05602ac14e2240d20088234416109864c022109204802400a2020c100002 0x9ec35c34d34ca3e038a3d03433d45050b05849e05050b349458341a342499ec2419ce14d9921458210497c5041a3145e9eb45da3635aa33359a133569eb351a13346a323459cd25d9912558e124da4b249a4a2458f52419052398a02318201597c41516f414da4914aa48149a47148a46146a45145a4414471614178813d6eb13550a05949d0513ac04da4104aa40049a3f048a3c046a3b045a3a0443d404145c03d3a30356a0134a19034a2713434c034a00344a38148a26134a37048a1803471c24ca200283da24ca2c0289fe354a35154a2b138a34054a1f0389e93409e945488024c8d5358a123546db134a24038a1d03484e25c7e225467f15471c144a2c044a2b34da123459b824996924184e14d71d14554404d4c00459e824c69923ca23028a1c0246a234074a1486c71406a0238a27038a2634e9e834274a23984823192513d8ce13541003937a031a11354a24138a2313438a03454315c4bf154327054a201443da044 13 8191 6 63 11 2047 24 16777215
def cc_22_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x2e1b469498de8691733e0f03c0b420c08 0x88125c8dc34ca153446f7144a43048a3e04478a24c6ed2446ee144a3834aa153469072398a223178a13d80113545e03d3a50359ed35c6a134ca42038a3d03468f4508221587c6150822349784341a352499ed2419cf14d99414550c04949f041a14344a43148a421443ad04445d14c3a41443a6044a3734aa143469062398a123178913d6ec13545d03d4e4035 10 1023 4 15 11 2047 24 16777215
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_22_82 (Nat.sub p 2624)) (cc_22_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_22_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_22_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_22_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_22_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_22_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_22_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_22_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_22_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_22_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_22_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_22_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_22_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_22_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_22_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_22_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_22_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_22_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_22_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_22_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_22_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_22_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_22_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_22_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_22_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_22_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_22_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_22_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_22_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_22_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_22_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_22_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_22_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_22_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_22_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_22_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_22_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_22_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_22_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_22_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_22_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_22_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_22_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_22_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_22_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_22_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_22_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_22_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_22_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_22_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_22_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_22_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_22_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_22_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_22_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_22_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_22_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_22_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_22_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_22_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_22_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_22_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_22_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_22_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_22_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_22_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_22_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_22_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_22_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_22_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_22_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_22_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_22_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_22_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_22_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_22_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_22_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_22_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_22_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0xa3a4934749168e8a551d149a3a29147451a8e8a2d1d144a422914845128e82551d049a3a09147a0e28f41a51d046a3a08b474110005a7d1b948a3709142f17a8d0aa51a054a178bb42ed5a85da750ba39a1746b42e4ea85c9cd16044a2b69b42e4e285c9b50b935a2707144cd3a85c9a511938a2326942e0ea85c1cd10144a1f69b42e0e28701450e024a1706d42e0d68641c50c34ea17068002d2e8509c50a038a0269d4224e28441c501349a024bb4164a282c92505828a0b0494049468202c504054a022bb404546810ac502154a020bb404144005a3d0035c9d18ad3fcd727462acfd9389fb0713e0d3a7e0a24fc0449f069b3ea4927d4124f82419f30893e05367c4a24f804d9d18a93a2d7a7b0aa4f60549d16bb3a2d3a79e2a4f39449e70893a2d367451ccef4549de2793c4d12778984ef03c9df6893bc0c27451acecc549db6893b20627640a4e89399d126b3a7152755a24e982c9d30493a20e67441a800b439ce28939c1126e9aecdd3559c82713904d27201c4e40349ba693374d16708a64e11449c20313840526e8a4cdd1459bc0993781126f0164de0249ba09337411400527cdb9489b709133f16667e28ccfb5e99f6bb33e95a67d274d694c9ad28135a1326b4204cfa4699f47d33e4a6699244d32409a605934c08267c92ccf8299a0491340902680964d012099f04a00292e5b1af4b635d96c6b92d8d4a5b1a8cb63509928b9324d42655204c91449934813241125b1a6cc834096c68b2d893a636284b624998a4b93149425b0af4b615d96c2b930ad72615a84b615296c2a33041125fda6cbfb4597f4932d85425e92e4bd25097a0b92f41425b02f4b605d96c0b92e6d725cda84b995c9732a12d814a5b028cb814496d69b2dad165b524cb605000148f2d09125a0a44b40489278b324f1465952e493b569608a12c0972580a84b00509276ab24e97a49d2ec93a4e92749b24e932565a8493a4692748b2aa4e25541c4a834995049b2a2502544204a824592748924e8fa49d1eca5a4c94b48924e4aa49c94c9392894629928c51249c9349392594307127ad264f5a0c9ea4d93e68127c1024f522c939249384992709124e09449c12492705524e0a649c1449894c9312892620624c40a49382692704b25c0e24a1a4c9434192849b252d024a42049424592704800290e4909a4920349098b521315a478a448f14491e09123c112425af48c9389192692320e24641a484b5a9096ad22d152425a948895c9112a92220624440a48493990926b21617242c2a48582c90b0492120e64241a800a3f90629120c12239e2f473c528e769d1ced3639d2f4804508e74b51f65723eca847d85c8fb0a11ce95a3d89447b1248f60511ec09239d29473a468e747d1ce4a63b92c4772508ee0591dc08239c92c738298e84b11d09423a0964741208e704a0028ee388a44711448e20911c41122962f452c5a8df6b914b1662962c46c35c8d82b91b05423602e46c0508a58ad14b14a355ae452c518d368b14b1423322846634c8cf6811984d2335a04660348a56b5192d42325a0452b568a547d18d1422951cc61c588c38a114a53a294a6c5294c8be8b117d142294a14529418bb069170d2a2e1a345c2398a52811671622ce2845984c8b308114a13a29426c5284c8ac8b11591422b0a64561408a508514a1062a49a45334a8a668d14c8e629420000a378a14891425222842442845e8508a513c932141a344cc50899499132502264204283458504bd0a09761412e448254890251120492240144480248504b511ad42235a04282568504ab1124e22241c441b4e883685108d022109844203088346b0a09521f12e43e24c87c2510f84921f01443e0248504a50a093a1e52a42824d85047d0a08f61d12e43a2548502550a04a61409443795c86f2a90a049a14092c3603886669d0ccd0a1991ec33b408670610cc8d614092430a5c8614a90c24a21849242802a8500530a00a2168ae42d15485a0310b4052140134280258570710a2d3a145a1428a3d8526810a40c21451ac2802400146709a4e21341c4123598246a3048d2a091a4c24136824691048d1a115a04123458422710840e2105a741234483f6a90489760e1a841c34483b6890705420e5a241c0508244ab04892609122c19b4883368904812a09024c1204882e47105c8d20902341204582b05104a92609520c1294d82648104c102094a2c1204400129f0429520842a3f445d7e88aafd0d6606daa40da3481b068fd0d46061a440c0487e84bd02b1520542a3f425d7e82ad025151fa0a73f414d80e28901c11201da6c03a4980a24901409201d20c0404480729afd0531fa0a33f414580307100253a004993f41447e827cfd04d9fa0973fd94c7fb288fd0069fa00cbfc1447f069afe0d15fc124bf9a447f3248fe0905fc5a23f814d7e8030fda131fb4223f40167e802afd48e1fa4a73f4014001296fca121f94223e435d7c86a2fc24e1f841c3e43497df6b8f90d05f212ebeca4c7d9488fb20a1f64123e42517d78b8f90935f4da83e99507d30a0f90915f411c3e80387c829cf9a531f340c3e41497ca6b0f94d51f202ebe405100128ef8a951f142a3c645d7c32b8f19155f049a3c63597bd6a8f7a8d1ef41a3c63517bb2b8f18959ee4ae3c62557b7088f56d35ed1223da0247ab482f628e1ec41c3d594e7ae688f5c111eaca6bd63447ab09af18951e30af3d3c547a70a8f18575e88aa3d21447a2070f440d1e30a73c614678c27cf30d21e61a03ce2307982a8f300f1e64a23cc03078c26cf184b9e4d2a3c9a44793048f184b5e392a3c814478e098f1c111e300cbc6015001286f12521e24243a645e74c8a4e98d79d31aebc214674c6b8f020e1e041a3a635a77f680e98d59d31aabbd93877b070ef2d39de5a13a6354776070eec0d1d31a93ba45474c49aed9141dc5a03b635476f688ed8501db5a23b604074c48ae988e5d311abb235c767498ec8511d95263b201474c2b4ec2d01d85263a615675e6b8ebcd51d301d3a603975b268eb2529d64a33a60387564b8eac951d301b3a6035753070e9ad39d35a13a693d74e680e9c0c1d349aba603400127ee92911d242237d45a6fa8acdf4d25d0daa3a1a34743068df4d05d01a43a00486fa4bce7d151be92939db5c73b070df4939ce22a39c0446fa49ae6cd51be8af37d15d732268e640d1ca1a5394346728472e58911cb092396024728462e52d11ca41a39413d6fa2b8e4a061c940a37d15a723280df4559be8aab8fa3871f070e34539c68a138da4c71b050e344f9be8aa38b818717028df4549be8a337d13e6fa26cdf44b9c40ae3881546fa034df4065c349a382b4a70568ce0a8e5c2122384124705462e0cd11c149eb7d0187020b8e04151be80b37d0156ff470df6539beca137e24c6fb27cdf40500049db7ab446f5288dea121bd422364c5e6f2070de40d1b262d364c566c98a4dd8d21bb0a43760486c96bcdd3151ba5a6364b526c949adc6971b8d2a3718286e3048d92905b85a6364a3d6dd8a0dba501b7420364a356d8690db0941b612436c0486c92bcda9151b51ae36a14c6c92a4da2971b441436493e6ce2b8d9c061b249cb65c5c6cb8a8d92135b24208009376c6488d8c1119d22d36215c6748acd844d19d1a4b5f3546be468d7c0d19d1a0b5d4546ba488d740919d12d35bb486b72b8ce8959ad4a633a2466b3298ce8915ac41a35234a6a468cd5a911ab4123522316aa498d540a1a909f353b446a7068d484f5a95a235203d674488d38d21a70a435023869c268d3c4d1a702434e0446742bcd2e531a5c9634b818697028ce85699d0ab348c546914a8d24d11a452233a15268e6b8d1cd519d0a7345c5468b088ce85359d09f3413586826a0d0c901a08a234103c683268d040c19d09b33f95c67f2a8ce84b99ed2a33da4467b048ce84b59d92233c1346760b8cec1519d00cb3a015001266c9697992d2d336b5c66d6a0cda1719b428325a56668498cd09119a01433402464b4a4c9693992d25330c586618a0cc213198420325a4665c4b8cb89519701432e02464b484cb2d219642432595e6574b0c96549951ae32a03864b29cca492192ca132582964c4b0c989419312432624064b04a0024bd920a232401461e4b4c3c959910aa32201461e494c3c9198791f30f23d63c690c78d118f02431e04461e2bcc6e5318dca231b818637028c3c569878ab31a25461e2a4c5ed718bdaa31783862f068c3c5398a8ae31515462a030c54051878a530f146627488c3c5098789b30f12e6200b8c401518802631004461e032c3c05400495b0cb48619688c32121864222de35e5bc6b4c2c9316f1acade35860f6b8c1ed4183cae30785c60f0a0b78d596f1a930624c5bc6a2c144996f1a8302b5c6056a8c0a0e18141a2de34e5bc694c011618022830024c5bc692b78d217e62c2fcc505f9298bf21317e4202de3465bc684be91617d2282fa24c5bc682be44996f1a02f43505e8680bda9017b5182f41445e8278bd29017a5182f40145bc2b4bc8941791202f22305bc2acbb4d41769a02efa405df460bb45517689e2eda405db460bb40516f0a52eb2505d6480bac8c16f0a32e9b505d3680b784b96f094ae6b585cd6a0b9ad21735a02de03e5bc07ab780f1719ac2e33505c6690b8cd016f0192de0315c3268b7a5296f4a32e01445bd274b7a4d96f4972de03000124eb70d216e0a22dc0485464bca8c9496cdae2d99345b3070a8c939519212d6b505ad680b5a4f16b4182a32365ab278a8c8d5518af2a315d5462b8b44551688a62d11445a2030b44051518ad2cf95059f280a8c559518aaacda3859b070b22539644a12cba4c597050b224f9644992c9240592460b24081644932a315458a2b8b14531628a22c512c58a030b14051518a92a314e5862b8b0c551518a6aa314c57f2b8afe5515fca22bf81857f028a8c5295f0a02be13054628caf25715e4aa2a3145576470aec0e15b0a72b6142572498ae40a15b09f2b613256d480ada8c15b4102b6126546288aca571594aa2b294c565258aca0615940a2a314254627ca8c4f5518972af95455f288a8c4b5568ae2ad15455a298ab45115180d2a3019546030aa617154c2a2a984c553088a8c0595180aaa823854729ca8e509535262a393e547264a8e4a9521202a423054724ca8c05000491aa1938543070a1cd65439a8a8734a50e692a7c0d9439a428734653b680a1cd154e09c29c03853769ca1cd114d5aa28725d52e6a0a5cd114c5a229715052f688a5c1414392aa8724950e48aa4f15149ca6294344527030a1c5654962a287151522690a44d11438a528714951f02ca1c5214711c28e23450e28ca34501438a2a8b93c517030a1ed3945414287a3950f462a1e4f54412028804050f26aa1c51000427a85a5450b2a898d17531a2aa633595056a8a0a8d14149a2633515028a8a045513192ea632554fe6909fc521318af27dc544fb4a898c5753182b27c4544c609c98c1353d0a227a0444ea69a9d49253c0922780244ea4829dc1113a8a6a751454eb2889d4135318262630464c608a9cc0e1390272720324c608898c0f93181b2702544c605c9ba1313742226302d4db0889a0d35341a2a682494d64889ac09134120a69b444d30889a0535345a226804d4c605898c099330262660444c604a9948e1320272640124c604898c07800425a619484c3288942d75285a8a5f9384bf070942d252f5ae250b414a14ba96e9312dd2225b9284b72489429452d62e250a4d4b16a09625412c428250a454ae69095cd11284aea509514aa298954061284a4a5415c4a128294a8e12941c25084e4a20989440b12842480084749e4a893c5511822ea4e05c4608aa9340d1181aca4b35449646892c4d1181a8a49c544932a88c09752442e23025548f0b88c05592342e23015548b2888fed352212224412447f48290cd111fca6a41a384830708fe139201a224014447f09a8c05511802f23dc5447b4a88c01751d89c23b1344770508ec1511802723004646007c8d8d211b1a023613c46c2608da8c11b41023605446006c8ce53119ca223403c4670a88c00b91801323001e4612a88c25111849223001d0010868ba5211742420945e4128a4824d79049aea2c0464126b88aa4e11549a20935a453680824d59049aaa2793844f07089ad39135a120935444a2708944d1049a922445441249a881141115a0220354443688880501105a222004041248a8248e50491aa1c45443b6888705710e5a221c01841229286d151048a0a19b5c4336a88244e90489ca1801641227085a9710b52a20913642b2608244d50a41c21024e42048484a5310940c21023e42025a842d010841821012541226882ed7105c9c20da4c41b05082e1110612620c02841702882416904da0209a4c4130508241580041fa07a4440f288765168eca2b1d93494096a88128d10249a1d93414068a880c510ec9269d9245402690804520ec8af2004543b22a47fad70ff49c1d914e3fa8a87f4910ec8a69fc3543b20bc764174fd09a1fa0343e66947ccd18f991c9f72443ee2487dc090f99189f5b443eb0687cc4f4f989a9f3b443e72687cc0f4ec82e1f182c3e3048764168f84201d90563b20aa7ba8e0f741c1ec04e3d80847b2930f64141ec03e3b20a87aa0b0f54121d90523b208c7640f8ec81b1e82443b205c79a170f342a1d902d3cb068780d28f01a31e02393c648878c090f01189e1b443c30687804f4f05a21e003d3b2058764098ef02e1de0543b204a7728e0ee41c1da04e3b408476c930ed01f1da0123b20487640780041d9d6b443ad29075a510eb4221be45e3aa2707544d0df22d1be45637c8a4748d20e90a41d204837c6bc743150e85a61be35237c49a736970e6d2a1cd92839b2486f8904e65a61be23d3958a072a500e54201be2353926b8724d50df0a69be14138e2b871c060df09c9c614c37c26270ed20e1d281c3a483870906f8178e0e2a1c1b5c3830986f8148e012e1c002837c07c6fa170df4161be03900106e6f2910de4a219145a3770b8645158dd41a1913493716a86e28d0dc49a19134136e8a86dc510c89269b604c32248a6d1150da0a21b41243222b46cad20d942e191156363098644518d842619114535f2686a4d28d49a31ada4435b2486a48c4d65a21a913d3564986ac0a0d481f1a9b443532686a40f4c88a21a534834a290694510d28241a5a3834b0706940d0c882f1a284c34505868a090d140e19105a3220ac67f150cfcaa1a034433f288644148cf1ae19e35432209c673150ce52219104d32207c660d60cc1a819813c330260662900cc41019804432206c656570cacaa19604c32b0886440b8c881319385c3270a8644078c8caa1919443232486440740041997ca5e2f94b4636d70c6da818d95c31b2a05f2958c592618b24431625062c490be52917ca4e2f949461f160c3e2818794c30f2805f2918c292e18525430a250614490be52117c9293046b0608d40c11a41823402f924a602d20c042417c85e2ff4b05f2148bf1ae17e0382f909c5f4920be42100082f2f60885ec090b30ad1661562f20a85e4090b30a51661462cc27c5984f4ba9a41753442ea2905d4510b302f17284c2e50885ca0b0b941216605a2cc0ac5c4550b302916eb5c2dd6a85ba4e0b749a16604e2d80b85b0150b601616c0242cc094598118b54a21660422cc06c59e570b3caa16794c2cf2885980b8b301316601e00105658ed20b1da21639482c72884ced7899dad16224c2676b24ced60af5ae15eb502bd2b857a540af42e133b562676a457493099da895c0262676a0566d70acdaa1599382b32684ced3899da51574582ae8a055c93099da4933b482a78b054f140a9ca61539402a70984ced1899da11514582a28a054493099da0950026267680536d60a6da814db4829b6804ce4f899c9e93393c2946b0528d40a51a414a3402672644ce4c4a440b1339302846a0508d00a109814524028a460514080a102214203c28548050a8c0a14101420142670b44fe9409fd2013fa3027f0404ce1589c9a81393402722604f09009e11813c0202720a84e40f09cd20139a302730404e405099c25136a5026d4804da8c09b4101338462696a04d2d009a41813382e26705200209c98da41319482630883dc5787b8a912f35c25e2704bc0d07b8a70f71422586a04b0d009609812c03c1ee26c4ac0f07b89a8f705e1ee0ba3dc1709342a12684c24d08849a0b0934120f705a24a0a04941007b82b0f705524647048c0e08f02711e0422424984840a08f01f11e03223d48047a8c08f41011e0261ee0a846a1708d42611a84423505846a0908d40e0f70521ee09c4621708c42a0f704d1ee0984541708a82a11504422a0584540907b8251138402270603dc1188902e1120541ee08a4428e08841c10b84e21708443a9308741410b83e2170644309008611810c02021704c3dc1108402e1080542100984200b08401210801c1ee0843dc0f87b81e8f702e2080b8410150820261040441ee05a3dc0b07b81310085c2010a8402130804220f70251fe4703fc0e07d0270fa0421fa4983f40a07d01f0fa0321f64803ec8c07d0130fa0121ee0483dc0787bc2a0f78441ef0483dc074004118f5b481eb0902e29785c5290f3b5c1e70702e29385c5210b8a3a1e16a03c2d00784180b8a361712bc2e2574774230b895c1da2983b45105c4ad0ec1401712ac2e25547511c0ea0381c929c392508741260e80281c927c3924c8724950e52401ca460394080724930b89541c629838c5105c4a90b894e1c22b83845505c4a68e003617129837a5706f4aa0b894a1bb2602e25186e0ae0dc15417128a36a8e06d41c0d514e1aa2843629306c4140d513e1aa2643544a86ad200d5a301ab0403544985c4a20d395c1a72a82e25085c49f0d095c1a12a8342530684a20b893a17126c33657066caa0cd94c19b2882e24c8648ae0c914c19609832c0f0648220c984c1930783240905c42d0c714018e09831c0f05c42b0c295c1852983121306241e0c285418609830c0f0614120b884a1812603021706041e0b884617e0b82fc1305c41f0b915c1722982f21305e41e0b90541760982ec0f05c8220b984c1730782e40905c41900081f16e4882dc4903812d07025616a4a82d4490381250702460e047c2c8950591220b21240e04642c2d20584a407015e15f4a81c0548571ae0ae1380e029c2b4910380a107013a1556a02aad00554980701361522b82a4530380970a7a5414f4881c04b4534aa07005e0e00ba2924d05240a09d94a13b28c28a5105140a09d93a13b26c2764b84fca209f93413f0282764884f0a209e13413b03a1c01704e02609c0440e00b426c1003802b0700551324702640e04902709204212e49825c0a04901f0920321240542509004a11809402012404c24a1304941e09201e0e00a82421304842207005211f2881c01384702e08e0540e009a2324d04640a08594a10b28c22a5104540a08593a10b26c2164b843ca208793410f028216488430a208613410b03a1c01304202e0840540e009420c0c03802308185c1030a81c01144011c0800380f209c1e41083f12607e0280f207c1e40c83c81507b2400f64601ec0803c81307984c0f30781e40783802207785c0ef0a81c01083801f07485c0e90a81d21303a42207003a0e006c1c617038c2a07184c0e30881c00c83801307001e0010361b6d2036da206d9440db088112978360a606c1440894b411295822529068b5c0d16a81a24d03441a044a4e0ce2b819c55022525044a460894841128f82251d061b580c36a0186d2030da006193c0c30781128d82f8ae05f1540be29817c5102251905d3480ba290174120224af05ba540b72581125482cdae0599380b30701125382c12205812c08928415c4b02249d054b500a96801524c02a4180449360a4690148520290280520480890bc140950280ae05002c0890a4136d7026c9c04d84009b07011213825d2204b94c0970581121082541604483a0906a0120d002409804803008906c11a1702342604481e08a0b81141302240c80081708648810c4900092d04205c0024ac1029502049200124a07f0980049181f41200123e0794a80f29101e4920012320754a80ea5101d49200115a0722900e4170008ab03724406e2a80dc490008a503593806b0980045181a41200113e0652a80ca510194920011320630580044981841600112505f2680a0528140a302e1440502740a04d81409702b9440572680a04881502602a03c05003c0a25101449a02801d002248090d20121a20241480480900928e01241c0240140020bc08613010c2202182c0430380041680082b01ea5403d2a807c5100f4920010520356b806ad500d49c01a83803649806c0a00d40a00104e0300b80601500c01601801c0020940041180a92201514402b2680544900082100103e0272480040e8071ac00e35001c690038d000709800e03001d48003a8c00741000e01400206c02a1700542a00a84c01508802a0b00540e0010320102b8020550040a600814400205c01a9500352200102d0080b80101500202600404400203c00655000ca20019240030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 2636 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 128 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_4 : treeBlockF 128 160 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_5 : treeBlockF 160 192 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_6 : treeBlockF 192 224 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_7 : treeBlockF 224 256 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_8 : treeBlockF 256 288 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_9 : treeBlockF 288 320 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_10 : treeBlockF 320 352 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_11 : treeBlockF 352 384 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_12 : treeBlockF 384 416 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_13 : treeBlockF 416 448 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_14 : treeBlockF 448 480 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_15 : treeBlockF 480 512 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_16 : treeBlockF 512 544 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_17 : treeBlockF 544 576 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_18 : treeBlockF 576 608 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_19 : treeBlockF 608 640 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_20 : treeBlockF 640 672 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_21 : treeBlockF 672 704 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_22 : treeBlockF 704 736 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_23 : treeBlockF 736 768 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_24 : treeBlockF 768 800 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_25 : treeBlockF 800 832 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_26 : treeBlockF 832 864 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_27 : treeBlockF 864 896 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_28 : treeBlockF 896 928 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_29 : treeBlockF 928 960 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_30 : treeBlockF 960 992 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_82 : treeBlockF 2624 2636 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nj_22_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_3 (fun _ h1 h2 => treeBlockF_at nb_22_4 h1 h2)
theorem nj_22_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_4 (fun _ h1 h2 => treeBlockF_at nb_22_5 h1 h2)
theorem nj_22_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_5 (fun _ h1 h2 => treeBlockF_at nb_22_6 h1 h2)
theorem nj_22_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_6 (fun _ h1 h2 => treeBlockF_at nb_22_7 h1 h2)
theorem nj_22_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_7 (fun _ h1 h2 => treeBlockF_at nb_22_8 h1 h2)
theorem nj_22_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_8 (fun _ h1 h2 => treeBlockF_at nb_22_9 h1 h2)
theorem nj_22_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_9 (fun _ h1 h2 => treeBlockF_at nb_22_10 h1 h2)
theorem nj_22_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_10 (fun _ h1 h2 => treeBlockF_at nb_22_11 h1 h2)
theorem nj_22_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_11 (fun _ h1 h2 => treeBlockF_at nb_22_12 h1 h2)
theorem nj_22_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_12 (fun _ h1 h2 => treeBlockF_at nb_22_13 h1 h2)
theorem nj_22_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_13 (fun _ h1 h2 => treeBlockF_at nb_22_14 h1 h2)
theorem nj_22_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_14 (fun _ h1 h2 => treeBlockF_at nb_22_15 h1 h2)
theorem nj_22_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_15 (fun _ h1 h2 => treeBlockF_at nb_22_16 h1 h2)
theorem nj_22_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_16 (fun _ h1 h2 => treeBlockF_at nb_22_17 h1 h2)
theorem nj_22_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_17 (fun _ h1 h2 => treeBlockF_at nb_22_18 h1 h2)
theorem nj_22_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_18 (fun _ h1 h2 => treeBlockF_at nb_22_19 h1 h2)
theorem nj_22_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_19 (fun _ h1 h2 => treeBlockF_at nb_22_20 h1 h2)
theorem nj_22_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_20 (fun _ h1 h2 => treeBlockF_at nb_22_21 h1 h2)
theorem nj_22_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_21 (fun _ h1 h2 => treeBlockF_at nb_22_22 h1 h2)
theorem nj_22_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_22 (fun _ h1 h2 => treeBlockF_at nb_22_23 h1 h2)
theorem nj_22_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_23 (fun _ h1 h2 => treeBlockF_at nb_22_24 h1 h2)
theorem nj_22_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_24 (fun _ h1 h2 => treeBlockF_at nb_22_25 h1 h2)
theorem nj_22_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_25 (fun _ h1 h2 => treeBlockF_at nb_22_26 h1 h2)
theorem nj_22_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_26 (fun _ h1 h2 => treeBlockF_at nb_22_27 h1 h2)
theorem nj_22_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_27 (fun _ h1 h2 => treeBlockF_at nb_22_28 h1 h2)
theorem nj_22_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_28 (fun _ h1 h2 => treeBlockF_at nb_22_29 h1 h2)
theorem nj_22_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_29 (fun _ h1 h2 => treeBlockF_at nb_22_30 h1 h2)
theorem nj_22_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_30 (fun _ h1 h2 => treeBlockF_at nb_22_31 h1 h2)
theorem nj_22_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_31 (fun _ h1 h2 => treeBlockF_at nb_22_32 h1 h2)
theorem nj_22_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_32 (fun _ h1 h2 => treeBlockF_at nb_22_33 h1 h2)
theorem nj_22_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_33 (fun _ h1 h2 => treeBlockF_at nb_22_34 h1 h2)
theorem nj_22_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_34 (fun _ h1 h2 => treeBlockF_at nb_22_35 h1 h2)
theorem nj_22_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_35 (fun _ h1 h2 => treeBlockF_at nb_22_36 h1 h2)
theorem nj_22_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_36 (fun _ h1 h2 => treeBlockF_at nb_22_37 h1 h2)
theorem nj_22_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_37 (fun _ h1 h2 => treeBlockF_at nb_22_38 h1 h2)
theorem nj_22_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_38 (fun _ h1 h2 => treeBlockF_at nb_22_39 h1 h2)
theorem nj_22_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_39 (fun _ h1 h2 => treeBlockF_at nb_22_40 h1 h2)
theorem nj_22_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_40 (fun _ h1 h2 => treeBlockF_at nb_22_41 h1 h2)
theorem nj_22_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_41 (fun _ h1 h2 => treeBlockF_at nb_22_42 h1 h2)
theorem nj_22_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_42 (fun _ h1 h2 => treeBlockF_at nb_22_43 h1 h2)
theorem nj_22_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_43 (fun _ h1 h2 => treeBlockF_at nb_22_44 h1 h2)
theorem nj_22_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_44 (fun _ h1 h2 => treeBlockF_at nb_22_45 h1 h2)
theorem nj_22_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_45 (fun _ h1 h2 => treeBlockF_at nb_22_46 h1 h2)
theorem nj_22_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_46 (fun _ h1 h2 => treeBlockF_at nb_22_47 h1 h2)
theorem nj_22_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_47 (fun _ h1 h2 => treeBlockF_at nb_22_48 h1 h2)
theorem nj_22_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_48 (fun _ h1 h2 => treeBlockF_at nb_22_49 h1 h2)
theorem nj_22_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_49 (fun _ h1 h2 => treeBlockF_at nb_22_50 h1 h2)
theorem nj_22_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_50 (fun _ h1 h2 => treeBlockF_at nb_22_51 h1 h2)
theorem nj_22_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_51 (fun _ h1 h2 => treeBlockF_at nb_22_52 h1 h2)
theorem nj_22_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_52 (fun _ h1 h2 => treeBlockF_at nb_22_53 h1 h2)
theorem nj_22_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_53 (fun _ h1 h2 => treeBlockF_at nb_22_54 h1 h2)
theorem nj_22_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_54 (fun _ h1 h2 => treeBlockF_at nb_22_55 h1 h2)
theorem nj_22_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_55 (fun _ h1 h2 => treeBlockF_at nb_22_56 h1 h2)
theorem nj_22_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_56 (fun _ h1 h2 => treeBlockF_at nb_22_57 h1 h2)
theorem nj_22_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_57 (fun _ h1 h2 => treeBlockF_at nb_22_58 h1 h2)
theorem nj_22_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_58 (fun _ h1 h2 => treeBlockF_at nb_22_59 h1 h2)
theorem nj_22_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_59 (fun _ h1 h2 => treeBlockF_at nb_22_60 h1 h2)
theorem nj_22_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_60 (fun _ h1 h2 => treeBlockF_at nb_22_61 h1 h2)
theorem nj_22_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_61 (fun _ h1 h2 => treeBlockF_at nb_22_62 h1 h2)
theorem nj_22_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_62 (fun _ h1 h2 => treeBlockF_at nb_22_63 h1 h2)
theorem nj_22_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_63 (fun _ h1 h2 => treeBlockF_at nb_22_64 h1 h2)
theorem nj_22_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_64 (fun _ h1 h2 => treeBlockF_at nb_22_65 h1 h2)
theorem nj_22_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_65 (fun _ h1 h2 => treeBlockF_at nb_22_66 h1 h2)
theorem nj_22_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_66 (fun _ h1 h2 => treeBlockF_at nb_22_67 h1 h2)
theorem nj_22_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_67 (fun _ h1 h2 => treeBlockF_at nb_22_68 h1 h2)
theorem nj_22_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_68 (fun _ h1 h2 => treeBlockF_at nb_22_69 h1 h2)
theorem nj_22_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_69 (fun _ h1 h2 => treeBlockF_at nb_22_70 h1 h2)
theorem nj_22_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_70 (fun _ h1 h2 => treeBlockF_at nb_22_71 h1 h2)
theorem nj_22_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_71 (fun _ h1 h2 => treeBlockF_at nb_22_72 h1 h2)
theorem nj_22_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_72 (fun _ h1 h2 => treeBlockF_at nb_22_73 h1 h2)
theorem nj_22_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_73 (fun _ h1 h2 => treeBlockF_at nb_22_74 h1 h2)
theorem nj_22_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_74 (fun _ h1 h2 => treeBlockF_at nb_22_75 h1 h2)
theorem nj_22_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_75 (fun _ h1 h2 => treeBlockF_at nb_22_76 h1 h2)
theorem nj_22_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_76 (fun _ h1 h2 => treeBlockF_at nb_22_77 h1 h2)
theorem nj_22_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_77 (fun _ h1 h2 => treeBlockF_at nb_22_78 h1 h2)
theorem nj_22_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_78 (fun _ h1 h2 => treeBlockF_at nb_22_79 h1 h2)
theorem nj_22_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_79 (fun _ h1 h2 => treeBlockF_at nb_22_80 h1 h2)
theorem nj_22_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_80 (fun _ h1 h2 => treeBlockF_at nb_22_81 h1 h2)
theorem nj_22_82 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_81 (fun _ h1 h2 => treeBlockF_at nb_22_82 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2636 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := nj_22_82
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0x33cc33cc33cc33cc
def s_23 : List Nat := [0x1144114411441144, 0xcc00cc00cc00cc, 0x30c030c030c030c, 0x33cc000033cc, 0x33cc33cc]
def g_23 : Nat := 0x1104114411441344
def ep_23 : Nat := 0x40020000000040000002000000000000000000000400000000020000000000000000001104114411441044
theorem epk_23 : ep_23 = edgePack 0x33cc33cc33cc33cc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_23 : KnownBin bds_23 := by intro b hb; simp [bds_23] at hb
theorem sub_23 : ∀ b ∈ bds_23, 0x33cc33cc33cc33cc &&& b.1 = b.1 := by intro b hb; simp [bds_23] at hb
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_23] at hb
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xca06503281940c615e16f01780bc05e02d09680b405a02d01584ac05602909480a4052029013849c04e0270138094229840d0001 0xe23001b040040d2007da000f13001d0600340500602600b84401605802a07004ca60091440112780204d003922006a3c00424800609002c260050440090780100d0018a200293c0042480060502192f04125207f4940fa9181ed1f03c2320762bc0e45481b8a503594606827c0c84c80309680112a06224c0c049413c9202705e04c0b40821580e82901904e02d09405811809c2101303e0210740320d80501900782e00c05a00e0780080ed1cb4fa226973fcd1e721a1cd424f9784972c091e50921c91a3f8e847714a8de13d19c1e14f825296ffe51df1ca1bc193f72f276dfe4ddac099b4092f632256b8c49d51491a9904f51b0969e811d2ec21a3503f4090767a80dce00199a682f2fa0564fc09c7b4118b801f0df03611005c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8f8f8cec8c1c0c0c0c0b28d888888886c68615958513b38312928210b0801 0x2004c7e111f03c7a0d1e02c76071a8146a491a028728e1c2346e4e1b03866051883c600d1782c5c0714934524d1493456911514450491192c464b1192c4a8f1213c44490e014 8 255 3 7 10 1023 18 262143
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa028094e508ca21846107c9f07c1d2741d06c8de340d0304c02c4a1280a0280a0280a01cc0700000 0xbc4d2e92c86052d92c680514820460a2b93436052a83ca80929134a24b2f94eb850ad13ab24dac12eac48a684a84119983e500c9102a3409a981ea007669248a05220148a902214c861025b5c94d424a5c9094239508c1421014 10 1023 4 15 10 1023 18 262143
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9041200e47038188c0592c160b04a24120903a1c0e054281406830180c02810048200200 0xb25138938fc1315830ce4c2c12c4a0e3e024f4913513cf2490f024be533b844ea513a13ce64923014e2913813cde491b014b25136938d81315030d44c2c12c480e34824ce8f33144ca490e814c60b3082c 9 511 3 7 10 1023 18 262143
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045020890018004001e08ec17603b01b88dc06e03701b80cc46603301788bc05e02b1054228010108004002000820400200004 0x502349f2713c102741c148109b48934532641614010230212e8f2589a4a82c2202126d02489848830900511c132341a0182c0403916132281a0182c04039bc97b752d6b256d14a59893b252564246c74858c8fb151d60236bd4657656ad8ab5914eaf285584eaa09b4492e0725b4c16a842b4e04e98085280ea3c1b4602e0f05b1807a240cb1012600229e0417ca64384485489088f20c922382481478da51200921b824 13 8191 6 63 10 1023 19 524287
def cc_23_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cbd5e0e270381c0e06230180c052265307c389c0a850281406830110804020100100000 0x570217e532f8a2551245604124052f09626810ba6a172972e0a85b850b5469684e26820598382902162912c0964f04c2802046042b91e5692c9006844042ada055130a90612c0a29c1626810a56a1489728ca851050 9 511 3 7 10 1023 19 524287
def cc_23_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cc6231188c4623118773a1c2d96c29d40a05028108793c1547638118804020100800800 0x5f021b8d736da86d25cd94a1b05735c2e2f0105d021aa53350a26993cd226970491701051814d04719e8d3389a668345b021964f3289a5a1245a0413e052c4984d830590215c4e25c1c2c010c469186d03089e6083c 9 511 3 7 10 1023 19 524287
def cc_23_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9444a025011848c0430e1810c07e23f01f80fc07e03c0de00f007413a01d00e807403809c00e006c12e21700b805422905402028 0x8704a850468383e830328282a810267f81e028127e84c7e044040340e81c6113c7d12c749207c04c7b8440483c450247a1347992c790147812c778147593475014741347392c7a94e789427713a769367612e749227301d450157204c718440483c550240201002124b7a5eb5a52b424ab3a46b323eb1a32b115aaf156ad94eac942ab93aaa136a892ea712d4492501122a685ea405aa3856a1052a004e9f84d9704c9584a94846940458b8448a0428903e8783d7f03c7d83a7c8367b035728347103270826448257001e0101d 13 8191 6 63 10 1023 20 1048575
def cc_23_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x80200801e2781e070948501404110034cd034094240902409018c601804210040100400882008002 0x8ea308e0208d03c8c8249384a918469003e8f8328f02a8d8268c01e030120584c8b03c8a8341b01c89838810340a8288884c88044040340281c86a408614c85840849248402882230818208083c80024 10 1023 4 15 10 1023 20 1048575
def cc_23_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x842108421078de0781c2701c0701c0689a06818242100400c4300931505014050140230802000800 0x9e9349e12c9d8149c92c9c0149a13499814989349812c9f14e9d1429b93a9b1369a92e991229781d45815050449683c960345a024170409003c950300584c8803c7b8340301c932409294c920409112490828 10 1023 4 15 10 1023 20 1048575
def cc_23_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xff7abb5b5d86532174b154a5b1a85395a4c24ea45209048240da6130180c0601e8e04604 0xb0b50b025caf9503b85c918348502c8483c91024908348402caea34ae13890044360348382cad244951448313c17014ac23c8f1448993c0a8148203c8e8248e0348182cab340aa9308d8443483c8102c8d0348082c8c8348002ca994ca91348c0447f83c318149883c740249803c73824a8244a7a3c9784c73034308241d848a604ca5844a503ca48342301c6c15ca304ca2844a203ca18345c0249b948a094467134050448883c7c03445824 9 511 3 7 10 1023 20 1048575
def cc_23_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd626b03581ac0ce2650b1858c0c60610b081840be15a15950bc35a12b094848c64211f08d0a58424210087042450c18408104002 0xc09306684cc003cbf824be938be04cbd83460824bb834ba014bb034b9814bb83cbb024ba03cb9824bc94cbc134ba844b90244a814f625af4256f2a4ef2242f1a3af0236ef95eed15aec956ea152e994ee914de814ce694ae5946e5145de144dc942db93eda13dd313cd193ad1136cf935ce934cd1327012e0612dcb85ec5852c104abf046bd03eb8832a882aa7029460260602146016708156c0449f03c7a8249e83c7a0249e03c798249d83c79024b7244b6a3cb61249d04c788345e0249c83c780249c03c77824b523cb49249b84c7703458024ad1306704ca083c76824ac1389a84c7d034610249a03c758249983c75024b2a44b21249904c7483456824939448713c1d814930348682c8603492824920348582c 13 8191 6 63 10 1023 20 1048575
def cc_23_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82689826089220881f370d93641905c9705c152541504c8d62c892240901c8701c0520140000000 0x3302765442c48757f0db3c175e022a90348d05b38a666d4408a7892051ae226643ccc049940d3221663814c9869900b31a0a6503cc9849910f320126383cc6849965332a9a64844c78798c0914e0a6202cc2829870b3080a6203cc3849850f308126294cc4a69860f3061226414 10 1023 4 15 9 511 19 524287
def cc_23_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2d29625094214841e3781e0691a0681a0681735c1705495054150541322e0b02c07410c4010004 0xdfa30df020e494ae2946e113ee0932e012ade926a8019070110994cdd93cdd1341b92cdc138d39340b128db14cda944081340692cd9240d894cd8040d7124d6828d4a30d4020d994ad7946d613ed5932d512ad3926a781906811d294cd2144081340f12c6083cbd82cbc020d094cd01440893c46814 10 1023 4 15 10 1023 20 1048575
def cc_23_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0a82a09564190240902407d5c36118042100400c430093150501405014023080200080000000 0xef14cee944ee13ced9342392c6b85cec14ceb944eb13cea93451814c5048c00446683409144db13cd093447014cc84ecb042c503ae8836be02ebc822a981a4701609144e793ce71344f81417940e113ce61300994cda93cd01340712ce4240e394ce3040e2124e1828 10 1023 4 15 10 1023 20 1048575
def cc_23_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc066033018c3c606303085840c205f0af815c8ac0d602b01580a422aa13869424612108d8c6422e11214708284101060808a001 0x1fe480fe94c7f0203f4491f9050fb23006c103fe129fb08cfc03e7dc193de0a9f504cb901e7d0093e04f1f1088f803c7bc12006052796bd3c3529dda54e6d1a7247b372359b4ad4d055a6429d3114285c9ebdc4ea5e26d2d1355c4970c848a580bd2905a9402b49414a4709d2304d8d42646012a2d08d1604587c2243410a1907d0b83d854174240b6040587102a80c13400095f30480a0227c80f3dc075c9488d9a3c0f0923904d1b2258d893471c9238c4d1b0258f5b507a92e10e571c5268d792c7a42835c4f1c4248e19346b4963ce8d1c22883f1346b0963cc0e1cc488d5a3c0bc92302111c0488dc23c058922fa0f1a9278df9246f89a3504b1e2680de9441f09e34e4b1e10601e148 13 8191 6 63 10 1023 21 2097151
def cc_23_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0280a0280912318c1f47c1c3701c0611806015354150541324c13044910440f21e0431004001000 0x8782643a0b21c0490d81c7c01c430130030690382c7c00e42c8f2084680893c8502642611207078550248451a3624d210068d713c8301e4148e2090590323839c9641e93a0e48506a3a82d1b3544b60824b0382d8141283a08172038328108082640211016058f781c 10 1023 4 15 10 1023 21 2097151
def cc_23_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0262982609824290240889a8681a0681a059160581333d0f03c0f03c0c3300c0288a0280a020808 0x8fc9e47c0f23b4711d02c8e11c46e4b24249d20a429011d47a8da3c25b1c92586016c6c096340891983c8c8164620922f0811203c8b81843c13213059008247c40e45490229299140408989244a0a222461108208ac2544e11a2407d118327c4154400997503c33012 10 1023 4 15 10 1023 21 2097151
def cc_23_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xfdeadad8b5b0a9a8a8a8a8a885807978787878785550503b1c18181803000000 0x985a04c04c2200892f83c7d40a4700d2060591b83c39c124bad225c4791b04c96c1e40a0b2590912b84c958224aa0b2540492981c9452849e1324e0892683c93016496092494911ea449211c468112180790a02c8081248a8d24426921834 8 255 3 7 10 1023 21 2097151
def cc_23_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x934470a2850c28603d19d06d846813209900b4552227092849404029d0cd846422e1170088c3c21a10d0040a2000820208004000 0x17a35ebcdad5dad5aec6a57434eb9da55cad26e36916fb46b79a15b8d06da68168a5ab392b59693ac44853fa3e7c91ed824fac027b5c13c68c9c9804d6b52655a131ac89855e4a6a52435085ea502951412a8508d4103e8641ed040ba7f0532f02296810aa80688f02d2284c844163620f2440592182c8400e4fad127c4893d9449e8224840f20f0592084c9441a41c0b2632812484c9201a41a0b1ae0691f82c8f816418072764993a94c9d02647a0f20b058339208f0260220d2160591d834828164740f20903938b489c09e4721326f0790402c8ac223fe09259029150347f80a452091fd029140347f00a4d8d426b4b9351509a42e44e0d1fb029130247e80a44a0d1f902933a349989c44811265068fc01498da445c111f704917814888123ec052210680d814 13 8191 6 63 10 1023 21 2097151
def cc_23_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x944a235188c4621508843e99cba552a150a84d261308a32980c060301108040120804004 0x14f230a74105348c2990414ba30a5810540d029f2614e044a6c1e5300b2950294803ca340a51e0b28c02948230a3c1051a8c28c04149b40a48985220f28e05945814a25205108c28727943020a11a03e08f00327941830a05a45008f1f02780183c 9 511 3 7 10 1023 21 2097151
def cc_23_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8333cc330cc312a6290a425488e206a1a068164509224812040900401003889524090240630cc03 0x2bf27879924af80c1e0492ba0315ea4aaf1235768fab94655692d3b092d000a65c0435bb48ad9a01844f283078aa82824412124052a209d4f842a481d50c0da8305d300225540d56605ab16915823c0209e120092ac26954018aac9e54e062ac4715592caa11c54e4b2ae69156a3caa8a65524f2a603152248a8d185440829a0794f024a5c0a53a0d2990594b014 10 1023 4 15 10 1023 21 2097151
def cc_23_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0f40c1300a2253942328c23084a107c9966419058d605812440900400e2380c21d4701c03400c00 0x5261228808944824b7526584532b62814204ca8c2754010a8407d30832a4c155b60995603449816b611a5aa4a2d30516c238afc965aa8e0f325969a38af8965b2d22d74996b23caf49e5a84a2d205168250b3d1c5784b2cd49166238aec9650e112c825163028b211c1e04b2c64715d12cb29a45928f2b927963928b1414586d22c26814023c0789e0108d2b027156930 10 1023 4 15 10 1023 21 2097151
def cc_23_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a14816401104470a3011808c04602300f0a7413a01d00e807403a01814b825c02e017009884032000c106001080800400200004 0x5fe0f1000498094cc00a20204d2fe0780a818878264681101605855024d25af690d4b47695a2346d0d1ee808d73f2bd9d952cdca566a51b3427d9993dc8c9e4fe4d5ee264ab92a2509364417b200b58b856c482961813b0909584046c0c216040da7f06b7e82e3ec155f8098210457d81e7b80edf2d22f86897b948bd8a25ea112a40497935cbc5a85e0972ef2b977150b411a5ccd32eb46975138ba49a59ad32ca68166234a05a65cc932c32995b940b65a559ed1aca47b72235ac49cd5c4c6810732e831b75a65c4532e12817004c 13 8191 6 63 10 1023 21 2097151
def cc_23_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0d0273389c4e246ef743a1d0e85f2c560b058288fa783c170b05124920822b060040000 0x18d82cc64166369031a2998c840c7dae63cd42f04b98e95cc70a84a6143180598b04cc54225a00d314059898249640e61c0b30f24987028bad1a6224e3102690d838c34165980d30b059850248bc0e60a4f30547182a38c1da460c513042796eb48b99a01844f01e2617f82c 9 511 3 7 10 1023 21 2097151
def cc_23_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4290a42549425094214841d4705b16c1b060d805c570549504c9304c112441103c81e0401000400 0x19f044cf41e678092530299d348ce41e6700921b02997248cd91a4ca133060612f82496c1a6648d3312698d034c141865a4f30f07995a38400166528c32804193238c949666093b2f4859723acb11b12e4b72a24b9084ac602361a0fb0406593826c9012dfc078240259093c 10 1023 4 15 10 1023 21 2097151
def cc_23_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c24e02683340902c60a3011808c042121010808403e11f00f417221884c0060030014109043841c00e005081840c00600108002 0x360298049341a8106be0632b071ae348d6da00128c0c107995028c841c536093586a1aba5cbd4ae6ac14354499a9a34b809a6a40e305071a8340d3d246080e291049be35adedab6f4d3b77685b925edb52d6d895b6b4a5b524eda1256ca91b624857da3e85d1eec24e75e2626312dd7494eb44959a243ac85ad542b6a213b4e0859a03accc1ce460e28206d0b831a08136040957a03c34012d31a26969134a28978044cbc9e5ac0d33a2919713cc1c205920d346499a294ccd89a5d613097278ac128aa41a04a08342691a093c258920200f32f48134844 13 8191 6 63 10 1023 21 2097151
def cc_23_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0602c9529a4c2611488426110167b2190c864279309148224e669341148040120100000 0xdfd2649a8d37e251be8289e92e642163694913a234d50266080c233469bc928d40206f00a33205198818dd9a46ead124d491ba148dcca25ea11330051b8a4cdc1224a28f36f251b7124a901265e0e305061b4b4cd3c2065c0e32d03119a40d9ca66cc502e0099960289211e6c84a363249448242b91e4de4d17d05812010 9 511 3 7 10 1023 21 2097151
def cc_23_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c1c71e3811c08e047023811c08233d11e80f407223901c80e01700360988ac40600b001704a4552025112809404a02110042000 0x3a1240e805339f040e9cd43a625ce94943a415ce8c543a2050e780d39c04ce6c0f39a034e640b398024e5c07248238bac8d0371383384d394348e4c9138414400c1138e0348888c38e020b98d039013ce3c4c38d0448bc0c3890344680f38902404c5338b13ce284d3880440b80623303cb300d02f02c2d009384144e0c4f38212400c053d245ef3914bcc349f24d07c624df10917c215eef854b9214de0452bbc146ee8517ab144d384fa621325644a898126ea817ba805ae7415b96052e5413b9204de440fb0303ae300da1a032e1c0b91402ae1809827022e1407b8101d 13 8191 6 63 11 2047 22 4194303
def cc_23_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2783a3d0e0f0381c0c9e42e570a9542a132984c2243e180c04220088402001000000000 0x3c1289e013cefc92744053bd099dd84cee11c76e4d3a1069da924888127668e11a069d8924ec01475c8e3ad269dcb4eed9a169e8e7b4463d913d26c9af5212b9e08dd783eeb01ee0c0ab8d04dc401e0a809752513a0049cf834 9 511 4 15 10 1023 21 2097151
def cc_23_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045022810448204101e88f407a03910c426002c11600b0058024212007083801c00a105002800c206001080800010000000000 0x3df3507bc4a0f74571ee02800324c708478f68491ec81400304c7ae068f580b1c200e40845e80e8b5001159fda293f935a7e86acf54d39c29a6bf324d6d0492b7c915f8120bee23d7d646afa0534e68a48c81457ce282f904e5f1098be005a7b60acf60139ca826bd803e7aa072ef00c9dd018bab03066a054a14098bf00f06b012772298f4c111e89a43d024479e288e9c111318a034f13c60e090f340d1e591a35014c794268b980d1e41a43c714413424804c1104d8a215a12878a0980ac081dc9a63c3044 13 8191 6 63 11 2047 23 8388607
def cc_23_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0582b3279044a211088441e8f0783a58ac05228140843c9e0aa502814068300a0400400 0xedc187f0d13ff471ff234ff49c7f84d3b6081ef834fe9a67520c3f86a1fba5cfd8a87ea143b50611a244fc8947e2493b408144824fbda66d292306061438248d1a07da503ec0819b028ecc18014d13ea471f4a34ec82019a0d00a299f31341b4107ca060b1489f194c60416054043e1099d4830 9 511 3 7 10 1023 21 2097151
def cc_23_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2151028813c29e04d0a2910838404201f08f807c03e01f00ec37603909c80c4860088a03821c00e007003801c00e0070008c001 0x6fc4920f81241d2388380690688e09889a42434e8426850808e60f118c1b13d38226b0640f5eb01a8360203060381bc0420b01e41503405e058e080720912041114c8200810384901a01441304a81e08d0340f9c101933802a51604c60c07a060093841448d28bd19514a321a4c613418bc49b1749162e0ad4581568aa29d148535ea8a2b8114266e274a284d8c109706e1228a20bd13016a2582b44605288a08cf541162201f44303d874078c240ea1c01b4370358540688c00ca1401742502d8300584ac0aa0b8134140258160480b408a0500f38101d772061018d720292e4042508062b90085420082e3b8030 13 8191 6 63 11 2047 23 8388607
def cc_23_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0ec0a8aa08a2207cdb46c1b06c183601805896050940501222a0a01cc701c0340c0300c00300000 0x220a408805321f84061e4921e82888412a1f0468780f9c18328760a94702630c078380125bad221ca48860901eb8444660f21302c82a0916c23886a4d21a034864492188245588e2178344708e21613486cd3a19b425c88e61823185c4f6169358560f5eb83583693214a44024511eb04484e0f21303416809211a383904d211034 10 1023 4 15 10 1023 22 4194303
def cc_23_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xe6eb32782b958a6d22893b5b4ca52a6530984c260ea69341a0d068228e44604000000000 0x8c0d222f9447c6112170348360b038920024132168348520b22113c826491cb8148820b2090148800d20881487e0b2080148b6d422d25c8b2541e185c87c0b20781461e0f20701487a0b01a0148ae8d22b13877a0d21e02c81a0511c0348340b09883c8580922a3488a6911dd8448560d20c82c72e1222803c89e0d22702c89a091d101c80cd71fc0448940f2248348900b2238247080c19c83851c0d10d8285980d21382c82c091c181c 9 511 3 7 10 1023 22 4194303
def cc_23_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xce16703381942ba45d02e81683ae1d40ea01500a415202901402a0050027052064141d0cd846422e111186882c21210414104002 0x4801248fe0304d08c23e01848424a90248d1f88f89b11947d12d8f624b14c0a5c9810c012448f22491e00a23881e4740248dc0291cc0d23801646d0148e82491cc0a2388924700288dc2491b40a23b11a4751388e4088f840d23781646c0149748b52d915a5a9af4b035a95e6ad2a8d4a051a739234d95249b2989157411eca523a94647326c8e24d11b49923592e468d888c6490a4c9014119827b2344ea4609cc8a13890e26d2144d63d09a1b91318ee0bd1ac14a2a8254520497b008ce48105ec01b4450356a205c990088ad80d09c01680c0890d80d2120162d80348460587200f21a8124340248440391a0d22339224661447f40890cc0d21081633a148872088b740d21001643203437e0590c40d20f80e4632348c42690c0111f781a41e02c5580690740b21781241c01c 13 8191 6 63 11 2047 23 8388607
def cc_23_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x821041f9378668c0d802884c4909202223aa740ca19032055091920150280500640c00cc1803006000c00000 0x24f13093a0c25134a93ed192023d9388d64b1399224c62a0397280c52424c91c4a2441247b40917004c6a60b1338208f213a3b0429300f9338328ae0a9ed0262ba068500164764d24a0184768e2401349288e23f93492cd223f24478a5124a93492606248b4890c9100594413c09247a3891c8d0671347b20d0ae02813a0904f8148f013a3a8428ac0e9ec8366a40b9330222b806a4581606e931c9a3c9124a244124016d023f13890c4c09ea4090653241040 11 2047 4 15 10 1023 22 4194303
def cc_23_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805c02c08ca65e1ad09584a4246322051008804402200e8a7013801c00e007002e293108843c214286103000c30600300180003 0x97e1125f03c97a090018149d65765e15a9de55a769558d6539df1426764e94a1363164b8391229d817a7585d9d413a7484d9d01322304a9ce11a730459c2111cb0429c00fa6e83d9b00f18903a9ae0da6a0359a60d1250329a40ba6682d9980b0a102a99609a630259820901d02298007a5e01d738d125124890851122a4490649250a3827a4d2502389044d1e9b5c9729724fa389705424093496e141ce34874ed325a2389668d2591389624d20085c95c8e256a349584e2559347be0d10f3449489223e9446a80b24f2382684d24ea388f84d1e6b4c9388e2541408f64d253840728d3175a3491e4e244934948d324e34443c93122a4c94250250040 13 8191 6 63 10 1023 22 4194303
def cc_23_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc296a429098e607a1e0781e0655906419064190641455011344110441102d8b02c0832000800000 0x26f84c9bc1116803499e0b26402497c0726e2406345326d84097c12a6d0468de0f9e00329b20a94c02631e0783a0129ac1326a84449a0f26702c98e0926884c9a01126783c99c0d05c02408c080c601c0e60426504c9921126403c98e0d01e02c97a07262a409885302184097a12a618468d80f9df8326780a94a82631807a61012 10 1023 4 15 10 1023 22 4194303
def cc_23_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40641b087840b245902c81640aa2540574cac3501a50d2807873c01d04e807013801714b805031c30e007002c31600320006000 0x2809ae5003509fe4b93f89406c0ae4f705c2be0502880905180a4f704e9e20851640e9ee01b35602e4d404457c06a7d80b00335c9f24a13e05727b82800305c9ea8bd3011768d1af51935da306b92c0d66001aad17352a2c6a3450d428892f51025da1c4b8db49657692ad0b252a144a3424942820af50315da042b87685646b0aacfd1529f82a33e85427b02f4ec05d9ec09d3d4126778214ed0418b0074f6c0d9aa8172680222bc034284059d081a4dc02c98a028c680d2728124c40149c806936c0b02180a4f33509e44b93c45427802e4e30349b405930c0527702e0030547f008937c0f26b01a4d102c994048e881023901e3c10307380993780f26a81a4d002c9920492fc071d09204e514c9c80812fc12a7182347203e9c4064cf80a94e01319201e0ea024cf40e14c01a253028 13 8191 6 63 11 2047 23 8388607
def cc_23_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xa25a2096663a5855805804c64634603683603602a62432401481401400a50a00a00a00a00a00a0005000000000000000 0xa4453290944a404f28f934076061ce04c7f01112683c5a00d01e02c1700929895ea605767a95597854a2e14a7c0519ac93e4da4c8b112a14c49a978569ea1569504e89812a9484675010a9403e6400ea918364a40ca8f02e2900aa8e82609808a8e01e978075d3b5ca2697286a50a105728095080cd728925ca189428395ca005427c85c8b6121ef0447be0d27c84e9e610a2d83aa2a0d9ac02e4d8088b081a14a05928b5ca2697289250a0c5727f9509f01717a8446ae0b1358209f013a790424d60ea878368b40a9ee8262c006852016a1ad72863505e09728295c9fc54023b5ca1097283a50a0c57282950 12 4095 5 31 10 1023 22 4194303
def cc_23_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b03606c0c4b88310620c41883105854b488500946280500a014014a280500a01402805000500000000000 0x29f12653d244a782514ec4915201253735ca6c6a14d49729a1280d705ca388bd3ad176041a6d44349a7e68b2a8d057a126d3a249a7248adac9046f0a6d38149a6628a7505069882d5300599ec0ad3ac1467b02352f0458ee07cf080c99f8152a102632e03c1d804a780224ee05480c6b8e9cd417812e2512501b02b811c5429711c52d234a582714ac4d1cb81c527348a4c6814944f292098259030 11 2047 5 31 11 2047 23 8388607
def cc_23_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xa404f0e7813c09e04d0a68134096143221810c07e23c0de00f00780390dc80dc26e03701b80d425a405a02801400a00500280005 0xabe8d2af1342180d2ad13c2120f2aba382000b2aea4eab890aada3aab28daac12daac4948282d54c096aa04caa6112a482c02a0700f1202c80a03c820a9e902a714c52c102a61245180a2a4230036082a814aa9a51aa593ea944caa492aa8e498b2019566046e0b5eb80d4adfb4ab76d1add25ab6a95ad8a4eb5e90ab423dac88ead5a36b4e8d6d295eb3e56ace956b2e54aca14eb26536c314cb0252abf146afa516b8144ad650ab513ead04f6b392eac84b5af03d54a0d4b18290f0084cd01dac206ab0019aaa062a9016aa2056a3014028046a1a5ca84942a095ca805420085c 13 8191 6 63 10 1023 22 4194303
def cc_23_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0e44902409024084e10841f27c1f07c1d256150541505411440500310b12c0b01d0701c03400c00 0x2c0140aea4f2bf930ade532b312cac4062a9814af6902bd14caf2102bb924aec0a2b9a30ae4082be14aaf051aba93eae84cab312aae2498b28190f4046b794cadc4b2b6818ad8052b2938ad253001934aca4b2ac018aca8f2b3144aca4f001924a92052b194cac4512ac13c124051af93c54c4d00483c 10 1023 4 15 10 1023 22 4194303
def cc_23_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x801f17c1f07c1f07c1a5681a05cd344c1304c1034010040100388e0380c212040100401000400000 0xb3c942ce14cb36512cd13cb32062cc014b2c922c5244b2a8e2c2944ad24f2b1818aa8052c9234b224d2c8034b184f2c583cb128e2c402cb1e93ac7242b1a8eac5236ad24b6c39256c00b555025b0a512c213cb06062c1014 10 1023 4 15 10 1023 22 4194303
def cc_23_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xed76395a5c5dead568ad4ba351885395c0c4592c1447d351a0b435180a45028140a05005 0x2c612cab406084834b160b2df24cb7a532c513cb78132ac818af8512d3124aa0052bd934a9e052bd124a9c052bc93452c052dcb50b70972db95caf04d2db050a9a052bb924a98052bb134518052da234aea512d9934b640e2a5814b60d22bf944b00492a5014ae6492a4014ae44d00d814b5cd02b8944b5a4f2d6030a8e052c4934aae062c403c200092d5348b0e532d493cb500f2ab018b4c522d214cb46512d112cb42062d0014 9 511 3 7 10 1023 22 4194303
def cc_23_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe25c0ee01700b21d902c81640ae157027913c09e04b1240720090048022871408614302180ec827411087843c01a10718206004 0x2f0348bbed000ea3cbaa4f0082346820a138020bb84f0c8124bb6060c3924bae062ed14abb251aec13ebac4c93812a33c49aea819b50046e9b48ba4d02e413c1820f0f092c15249055024b9c4d2e692c3f8052e592c3f2052e794eb9850ae513ab924dae412eb58488f081d3e80571635ec56d6b12b56c48d4b1034ec3ed2b0eb49c36d230bb46c2cd0b0a341c24d0304a5ac0c95b01a4ebf890af0a3eace8f6fc95ebe054af494abca51af193ead44f6f192ebc24a6d5922b4e486ef03ebba0f6ea03c1f60e460035ba20cae8031b8e0c1a00294dc084f001d150056c914cabe062c892cabc0608603cb200b2e2b44b88912e1944b1e4f2e1044aba062c714cb3c4d2ae018b60902cb14cb2a4d2ad818 13 8191 6 63 10 1023 22 4194303
def cc_23_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xc05ca9b48a44ce37188542210fa7c3a97caa542a1349845194c060301108024100100000 0xbfc8e0c382cc04d2300a3cbfe4a2eb03cbfa0a2fda48bf48c2e7820be84f2fb924be4052fba30b9c082fa230b9a082f92303f8082fc340bec512fa93cbe64b2e6030be2052f693cbd6052f6a30b96082f5a303f2082f7b40bdc4f2f612cb940c2f5014bd0902f3a30bcc4f2e4820bc8d02b2a3c0064f2e4030bc4d22b2a3c0064f2ea83c 9 511 3 7 10 1023 22 4194303
def cc_23_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4354d42d8b42d0b429498e60892206a1735c152541504c930448b62c0b020c80200440882008002 0x2f134cc3c932f004cba610308b4ac0ed1b0123dc388d6f1139b544c5a10394e20c70ab4cc345330c84cc30102f7948bce512f4124c2a932f214cbbe132e9040bf453afc142bc84fad7132bde4ab099263c407455815c208d306928c160a308238bb80b306a38bb60b305a383200b308b48c1e9330723cc184a2ed03cc140a304250c0e8e2ec82cc0a92302238bcc512ec02cc004a2ff028c008e2eb82c 10 1023 4 15 10 1023 22 4194303
def cc_23_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c8023831038023c11d04e80720b901a0ad0027093009804c0260130070a3411a00d006803401a008143821c00e00700188003 0x31ea38c7a8e31fb48c7c9131e23cc2ad230f3401820f00e830ade532c294402a06049014c6e0f073824c6e4b31c23cc6c1331a8440100d00b02ccfad7b3e352cf6d2b3c346cee97b39a52cde92b36a46cd88fb35a3dcb68f2f0a35ac88cb2d15ecb056b27956c9454b2214ec8252b20146c7650b1d136bc24d71c92eac84b5b083d55e0d4f182d158094d181dc680671981504204718b48c60d1317944c5c12316844bf64931535cc52d431425cc4e17313050c108d30f34cc468d311038c420d302b4cc04d0302234 13 8191 6 63 10 1023 22 4194303
def cc_23_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0b00b8a0e802007c5f0785e0781b36c1b0685374c1304c130358d02c8b0284a0154501401404001 0xcc08e32f82ccba8e07392ccd093b33a42ccc8eb32236cb252b29946c904fb1e132cc249b2f12515c0b72e025c7006412811cb28f32a92ccaa9032a14cca21032892ccaed732b350c50972d1150ca64b32905cca01432714cc9a51304134b4c4b326018c9605324924c8e0a32392cc468d2b7138c904b323038c8a0d302134b004b321818c840531ea3c 10 1023 4 15 10 1023 22 4194303
def cc_23_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x9845204e47038188b2582c16094482412074381509241201005628108802410080080000 0xd00d133fa44c505133f044cce8f307134ce49233323cc7e50300934cf493337234c465333c84ccce902db944cec5133a93cb444933a014ce4d233893cadc49338014ccc92337234b665331f130b5a492d4934cd48d32a134cd20d31e930c924f33283ccc68c331020 9 511 3 7 10 1023 22 4194303
def cc_23_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x960451a2811018804306006fc17e03a15d00e806c23409a00d006803011800c006002c11600ac14e227013029804228084000000 0x350a4cd40912cf23cbf64934f828d3c09333938c7a4c34cb4cd0e50333138cca062c2240c3453332128d2e1334b040b2a8f2f4124d280a349824cb24e2fa924d20d4347a5cc5e57347050d1893345a34c344d345038c7a4e344340d0e9231e138bdc4932e938d0892341a400228c32e1381844b35635ad56d5b5534ed4ed0b5125ed3a96b4e256d3694b4d24ed3092b4aa46d2490b1ca3ead08f74895ad1a55b4494ed0c50b3613acd64e72d938bc64dab4131bc649b1d1256860e53903118c0b742829d04094710212cc0643d811 13 8191 6 63 10 1023 22 4194303
def cc_23_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c04d0640b10488044022010047c13e01f00f41702b800bc25c02e017009884421a20d0068024412008044001c10038000000000 0x35f09a61e340d802896004c35f81e6bd030b082798104d01700c09f014d74489ae48f0018926b8024262079ad00935a09a6b6244016099ad40f35981a02f02cdfa8bdbe514b7b9a4ef4341de44bdbb894b61126eb724add848dba89176d92268623eb5e465b6857b6c0ad6cd156d8c2a5b1453b610a6ec113ec76275af04dab58996bb12ed6e25b240135f10229e402d15e04a6e40775900ceb101504e023abc932cd11a6ae128d5a05170c9732c8ac699248b7a469a305331e098584234d10281aa44a35401466a128cd2031a98d23529a259a248c5e2899a04a3520246a3044 13 8191 6 63 11 2047 23 8388607
def cc_23_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4ad0ac9de741d0705c06c5b06c1b06c183601805c50740100401004010029864180600902000800 0x370238dbe0d36ea382624d374b4edccd0b43a39dc88c76c94ada251b7093edbc4f71f12ad8049b6e03d1620d75b0190560476ca44da449369a40da453367840d9e4d36bb50dac9736aa50da854368934da017367050d985336593cd944d36492cd9006363814b2a8e311a3406c0e066834d88d235d24400651361844ae68c35f020 10 1023 4 15 10 1023 22 4194303
def cc_23_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8dad8d8d8bcb89c98987c786a6868684c484140393838382320121010020000 0x374a4cdfc5137e348df69136b944df4112d8240d0e8f31f948df04d34424cdec8d30f134dea0d374b4cde651378a44de08f36a124dde0937694cdd653374238da64d373834ae649372824dc649371028 8 255 3 7 10 1023 22 4194303
def cc_23_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047023811c086243021810817a2bd01c88e407203511a80cc26603301980cc05e22f01780ac45602b013889814c02115080021 0x1c78d438e92e71c150e360a1b940c2c29226e4140bd0249c600a38b81271534cd324918f84c2f3092585340e262819b84a38902071014cdb2261c38d438692870c15ce160a000c9335d11e709124e1005000c5338309a6ba12ce0a031b744c0091a2703248e044883385136e09872e45ee5a8b5c9915b90a2971f35ae346adc10d3b5d9a6f1924dd3049385c9178b120f1423de2246bc3c56b850ab70714ed8a29bc1c4fb8209ceec132dd4263b6c4c3368955e5126e0209a4ac12464022f000418ba072f100c4b380c87d011 13 8191 6 63 11 2047 23 8388607
def cc_23_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xb015802b053889c04e025091c38e047023811038804209d104a8220910088044022011008804401630a04500280120821c100002 0x39f89211d024e7a4704680d3a21a7741342e80473cf88c79e09ef0513592607a47c0d79d01e739034d700580b80701b890169028100041cd49039a0a646d040e642480d00a39b0a5733146e6227dae04cb380955ea1262d203322c047c122f77e452efa693de8d07bc92d775256ee449ddbc93782122eb7242cde4757a48dbb70af76915aed02add8c54bb10a3704145ec227dd804f7ab89e64113aeaa26dd504d7a509a581132e9225dadc4b649026be40452d00521fc084e680ef4601ae8a033cec0639c00b737015e600280b40477489872c35ce564b9ca8943948ae72805ce4e0a1ba04c37381871e344e4a471c908d3730a070e134e46071c880d3901a66d9130 13 8191 6 63 11 2047 23 8388607
def cc_23_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0b82b3ac292a4218841e3691a0681a05cd705c152541322e0a1280a0190330c0300c00300000 0xebc903ae94ceb810324924eb40a3af94aeb651bac93ed724cbac12abd8498b50191020470ab48eac923a6a40e0c512c213ce8e0639c814c208e3a9134ea20d3a7924e9c092c4a38e980d3a9b4eea0d0b0e239e9a8c7a593de0c4d64a83d7cc0d75d244e0a513a413ce8e4d04f814926531f2944014113a1a38e844d093034 10 1023 4 15 10 1023 22 4194303
def cc_23_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x859f4789d26b5936097258936489123b4da328a52649826098260751a4681a0681a0450e42301000 0xf02d23c0244e40513a8134efe113a0818ce4923ab144c2a4d3a0018e9e4d39f818e9c0d08e82cef88d3a6944e2a4d3bd834e7c063afa3cd924939b024ebc4b39a814eba4d39a014eb84b236814ef0d43bba5cde6573ad92ceec14399814c924f399014eb44b01a014ee88d376934eb24b3b9838e62052c4934e7a0608d03ce98093b8b48dd6513a5934ee01139e018d92523b693ced84d36a12ced6063b5014e58d738f144ece4f3b3134eca063b2014d744c338938bd84d2b7128c084d35c92ce900639d014 10 1023 3 7 10 1023 22 4194303
def cc_23_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xc216102f857c0ba1571ab815c0a62500e801400a004d0e2911408a04111f06f807c03e01d86ec076039098902680c18408104002 0x1e7c493c981479d124f24051e6c492080147a0234f3c289c404d3ce096791038f34029e608e3cb91a70813419a0687984b0598920b4024f26269e484b20800a79414ef22285dcc4eb8409b68a12eb642447980760600aec324c06c479e3c4a3c70920133408be090f1c100ca12078a14cf120805dc8c3c301878b34af1068d17c8e4e8918f8713df0a26bdc00e761818fc645af848adf04d7bde1ad7bb356f6c6a5d24d3b611a6fb524df6448b8808f7d891d7af239f4e471e988dbd291afa3234d24463e8457bcc8a977214aede293c1c51b610a0f07136ec426ba244bad889145e04978c0823300f7cb01d795039f20071e340dbc601af840342280627940745900af2c144ea6269d100630809a743018ea4249d080609301e751024 13 8191 6 63 11 2047 23 8388607
def cc_23_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x821041e2bb1760ec1d83b06cac91812e252a95128223440881101f33e07c0e915822838c700680c00cc01800 0x36bb4cf808e3dfa34f7c0e3de834e52573dd238f728d387134f700e3db834aded13d8248d184b3c3844f548e3c3034f528e0bb834df0d33d4238f68503d9840f0a0d36234cc468d3cc038f1e0d3d834cf50d12b7a4cb24933d6940f58103d5130f520c3d734af56d1ac6a3df508d7b8939d884c6300397900c6caa4ce12493cb828f1c0930d14cd164b2da120f4453bd0142f484fada132ee84ab849263ce0745a815e52913d1124f280a3ce93cf3e493cd814 11 2047 4 15 10 1023 22 4194303
def cc_23_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6053029814c09e24f027813c09e04a165012809404a02501280883410e0810408203e0db104261a18b084841c20230004000000 0x3ee144fb64f001924f98053ec94cfb0513eb93cfac4d051814fa4133e8844fa00f3e7834f980b01d81c08e480b6028106083e5a40f9453021840f9852be4946f344fb77932ce84aaf89262d80667d811fec977ed25aff495bfc255f3293b77242ce68eaf8236fee57bfb15dfea53bfa14dfe6533b194afe451bf8945fd851363142fd64fbf413dfc64f32513afc44dbef935fbc4d2cb932fba4bbed12d2d60a4410213a8077ea81afa8067e9818f9c05be6815f900501d011d98d13d7248f16112c9244f14093d6a38f120d3d62383280d37f35cf8a973d5a38f88543e1850f100d366348 13 8191 6 63 10 1023 22 4194303
def cc_23_63 : Nat → List (Nat × Nat) := unpackCursorV4 0x826f8df03b368ed0198b30642c816aad054691920240426840cc1632c05808310020034c680580a014028005 0xda64d3f392cf960532a134fe0493e5014fde4d3f312c086053ff350ffa973fe15cfdc4d3f292cff6143e4814ff257001954e3c513f513cfc24d3ec818fa40536a140f3c4f378930d98533f493cfc04d3ee12cfb0063e8814da6903f814cfde103ee14afdc51bcf13efda4cb3b12abec498b701910a0473a938be64d2d1128fd4533f4944c104d3ed92cfae063e8014fce9032a14cfcc103ed94afca51bce13ede04cbf212abe6498b6819108047f094cfc0512cd13cfac063e7814 11 2047 4 15 10 1023 22 4194303
def cc_23_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xae45702b814469c1ce023111808c041160810408204101e88f017803c01e00f006e2b701b80dc06e03701b80c465c1ae01310026 0x81214e7fe14277813a81f13669012e5b91221eb01d0ba01559e35c81d25c81c25081115c80c05c80505062f14468f12c5b812081114e7fd1425b813a81913677712a70c1261ea01d0b901581735c81635062825c80b05c80405000335c81225081115c80105000315c04645c80e25c80d25080c15c80b15080735c80635080525c80425080115c0d705c1e912c0b71240b802480114e7fb14277613a70b13668e12e5b61221e901d4c201580f45e7dd45d82435e82335d82235c7bc35972635582135282035181e35081b25e81a25d81825c69d25962525581525281425181325081015e7f715d81014e80f1497fa1427f814177513a70a13668d12e5b512280a05e80905d80805c1480590d60558030528020518000501e801d0b6015 13 8191 6 63 11 2047 24 16777215
def cc_23_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80be58ba8818617a67a07a07a07a07057007007007007007006655a65a05a05a05a05055001da125120120066003000 0x84134c84034083f24c83e2400d814c82c45e7f645d72e34d84e3498493457b634162c24d84424984324569b24183b15a83a1598101567f61518101468391457a113e6f213267712a5f91260de04d84204983d04514204116f0190860117fc1447f915472c35c6d735062825c59e2500d705c0460508382388372346c91388360388350348313488303405a613082f03c82e0306cc14c71e14459a13c60813403b0180a301482b04c82a04482903c82803403c02c83b25e83a25d80f2557da25277924a70f24669123e5ba23283915680f15583414e76914a8331466d814283213e65813a82d13659f13282c12e7da12d1ec02d0bb0251da01d82701982601504c0116d735c81d25c81725080e05c80705072c35c81c25c81625081215c80d05c80605077814870d14470e134 12 4095 5 31 11 2047 24 16777215
def cc_23_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004e0a3111808c04211f86fc07e03f01e06f007803a099102a81400a0050028014005142801400a0050000a0000000000000000 0x85e13c30f03c86124e86024285f23a85d2366a812d5fd12543b02d2c502585314c21b12c85b01885a0142e62404620483ca04085624c29e14085504022213085203085734a85434685323d8512354621392db13177b0396f50318a445a89f45689a35e89935287f34d87c34a89534689134588f25e88925a88725688125288024e87f24d87e23e87c23d77a1496f41416a713d5fc13569212d87b12a87a12987212887112687012586812456b1214610493c904137703d2c403536202d86502a86402985c02885902685802585002421a02184d25c84c25072915c84b05c84a05084824c8472445fb124846028845024 13 8191 6 63 11 2047 24 16777215
def cc_23_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8760c92e4aceb0ac283a0280a02627a1a45cd705c17050d40501222a0a0280640cc300c00300000 0x10fad321f526001a348752510be0a21d51e2f41248670510b6091aa51e2ffa345842790f28d1d749a43c0346492790e80f21dd2743b2428754750e68d9d6096aff92537905a58e0961aca62b712c8660310b4051879203be1486f62810dc9317dca04368405732610d40c21bda543634686b47b0d28d5df09cb099314630727960c617d1e433928866248512090de09e1629342330790c68d21889a220034 10 1023 4 15 10 1023 23 8388607
def cc_23_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1602e5629b46e310a7d355a0c259235108140201008040174b05128140a050280b44204 0x21e49443182875d2790c40611009e43c01889e68913a912270a243b92889b0890c20a22211a43b128860050c924d21780c18793487403113093225ca64399288960990ba0a15cc9242902486a248444092251264499408692491241021441244834888e49911a4a22309244582888a0491109422191e4429288842491060a22081243ea480034890fa8f21ac92429824 9 511 3 7 10 1023 23 8388607
def cc_23_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc066031878c0b645b02d815c4a81d402a01443a20510249124092045121070808404201f86fc06e40fa06062821400808304006 0x8be23857b1348bd0348bf34e8bc3428bb2398932317b413d5741354a803d3ed03522f34c8b114c8b904c8b80402eb2443450282750204711348b512c8b40188b314a8b214627513a4981368b112e8961226790195bc0118a734c8af14c8ae1402e004c4a714c3ec1442340448aa2388a913422a0348ab34e8a83428a72398922317b313d7121354a703d2230358e245e8e145a8db4568da4528d835e8d33528ca34e87e34d8ce25a8cc2568cb24e88024d8cb23e8ca2398952328912318c914e8c814d8c214c6411496171458c11428c01418ba1407b213d7111356781295bb1218b704e8b604d8b004c3090492df0458ad0428ac0418a60404a603d3eb03534402927302189024486f12485702486e1248560245f712485502486d12429e0248a335c8a225c8a115086c1248a0050854024 13 8191 6 63 11 2047 24 16777215
def cc_23_70 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a1142284057e2fc1e1bc0744e09b1306600b89612a248c901099d4328550919202403cc780f00f00d001800 0x47025c8df2b91bc5423742e46e0508cd4691b2d222fc984558308be2611540c15ed1845483022a46117a0c235da646b2388bc2811aa4d22a02046a0348c727916a0f1e749e45a03c8c62788e20f234926468a3c8c52991a04a22cc264678288cd6a11884f22c81e43eb4c0034991865322c42643eb4c00349917650229c202c034c8c32991721322bc20311a4467a250b7c481e749a46392c8c603118a52a310a32df13a7a426d1864ba25c911a3019276023176d31868a645c04c8ae080f68931c4d222c2944 11 2047 4 15 10 1023 23 8388607
def cc_23_71 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046023011808034002000fc17623711b80d426a03405a00bc55e02d09680b0158027143421800c006003001800228004000000 0x8d924488823c8fe1288fd1248fc0288fb0248f834c61a14c5801402e004c22f04056e1285e812421b0282890245892388f202c8f223c8f334c6152485952308f102c8f00202382388ec12c8ec23c8ed34c2dd2482482308eb12c8ea12092245a91e45691a35a91935691834e91734d90834c8ca34587c3428ff25e8fa25a8f92568f72528f62468ca2458f523e87c23d77d1496f714167b1395bf13169812d8f41298ef1255811214640493cc04134703927703136802d8ee0298e90252300218e73448e61488e51448e40488e30448d9344 13 8191 6 63 11 2047 24 16777215
def cc_23_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xb52d0b42d0a52729865194250942238822080a00801e2781c2701a2338c024c9024081200801c407 0x490b5c8e74b924054247c2848ea4c8864692384a246c1448b35889d4b91308d225122483a4c9152812281024489e48883c90f26121c0c16249a4860182380692140b2459a5489b4690649d1f090a4411b486a3590b272c7e4c5a6496c7992590907260e0c4da416c768259074692084d24041a48212c9012591ced122192448323c90529120651240824480044 10 1023 4 15 10 1023 23 8388607
def cc_23_73 : Nat → List (Nat × Nat) := unpackCursorV4 0x92045122811018804306181081763bb01d80ec07603519a80d406a03111784b815c02915480a0150023151800a10010000000000 0x88e34494023893f13493e03491624891523891423888e3508e025c91323893a15c93915093805c93705089034c8cd2349351389341349330389320349303448e024492f14492e0448f82488d223490c23890b34856f14c60413492b01892a01490a23890934821e04c2cc03492702c92602494145e93d45293c35e93b35a9363569313528f534e87f34d92d25e92c25291824a9172499082488cb24687f2418cb2368f62357b514d71414562013d92913992813563b1316aa12d6031254a904d3ee0452e803d92503992403530303137a02d2cb02591634c8d7244 13 8191 6 63 11 2047 24 16777215
def cc_23_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43e83c0ec6d43a83506a0d41a8302d46a81502a04c4981302604c098109610420841082103850b400800000 0x257d2e4aea5c8906911ced11698a43179442590905ea11000d2a4442409582992ae502558264aa84088e4991b2911688942fd924253050548092549a6001a349512712a00e2535244a624059e4612960b2528104a3a489464804a28c2514964a212095a6bb29ed6a579ab4ae35592c69d132d0a56d2f4ad25d95949d1ee92a55123440a4295347d29e8f59f09cae013169b25b29c4a652492acb9213480724f00c4dac16ca402994304a494086289a247c240 11 2047 5 31 10 1023 23 8388607
def cc_23_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205902c81505a80540174cb805c02e01700b80522a901480a404a2240520090048024012007c53e01f00f807c03e01a14034000 0x97f14c97e14425312c97d01897c0149a435e9a335d96d35594f35291a34a8ce3469a225696d2559a124e9a024d99b24c8fa24a99a24699924599824488924299723e94f23d6ac13d60913569d12d99412a99312998f12898c12698b12598a12459f12137c03d2d103536d02d98502a98402998002897b02697a0259790242520218cd23497613897513497403897303400335c97123497013496f03400325c96b14c96a14460813496901896801496504c9640442d003496302c96202496d45e95345d97735d93b3598db35597235196e25e95b25d96e24e96d24995e24295c24191923a8cc23696c15d6581596251559671516ab12d60612596605d3200592ed05596105137b02d2ce025 13 8191 6 63 11 2047 24 16777215
def cc_23_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43a3e8328c82d5b42d0b42d09da439024084d9864190515405014050140500e62ccb02c08302000 0x483a3499f26933c0d2675274a924299c4751a28d9abc96b0792537f05a5ae096239264ca92898d2493100a25f8124cb24c9954892a28f17ec924c382897d048d5c8f18311a2cd13c992468ca84d26441a4c824e9514852388ea3411b3f212d60c24a6fc0b4b5012cc714c98d288b444b26180c4be0149894993109125411e4c3928986248548090df49e16913424d0793068d26089a18d03498149d2a090a46d1d467a366ad25ac1449536416969025 10 1023 4 15 10 1023 23 8388607
def cc_23_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xce2e7033819c0ce0611af07588ac05602b01580a22d102881440a2051028812c6901c020d4c5c3281910c50e241120060c00c000 0x9c03489bf34462f1449b40489ad0445a634c9bb2389ba2349701349b30389ac03462824c67f1285c41209a614a97014681913e5c413292f12e89c12234b01927c0119b63489b53449b41489b31442f504425934c9af2389ae23496f1349ad0389ac0342f024c34a02827b0209a514a96f14650f13e27b13292e12e89b12267e0195c201199745e95a45d8e234d9c734a9c63499c53489c43469c33459c13449313419a425a9a325996e25695a25196e2469a224592d23e89a23262c14d9be14a9bd1499bc1489b91469b81459b714464a14167d1295c11212f404d9b204a9b10499b00489ab0469aa0459a904431204134902927902190724c99212898302865413c99f12c98201831a13c99e12c9910189a734495f24499d23c9a61449901289a504498102895d25491d2488d12448862388d924495223c99612898e12498902897f024 13 8191 6 63 11 2047 24 16777215
def cc_23_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xc006002e87548aa05502a81540a02d002801400a0050028012868e1c7023811c0881bc20b4c445220110058c2031000020000000 0x6d32409de14c9dd0409df34a9dc34678023981f23193f13d8d51354670393d00319da2389d92349d81389d71343df0349cd24c39723c9d31289d21249d10289d00243a73404660483cf0403a12409cc14c9cb0409cd34a9ca34646623951523193e13d8d413577f0396fa0319f545d9f345a9f94569f74559f635e9f535d9f434e9f334d93d24d8d324593123d9f223a9f12399ec2389eb2369ea2359e923488123177e1496f91417b613d9e613a9e51399e41389e11369e01359db1346c61314650493ce0414aa03d9d603a9d50399d40389cf0369ce0359c90343960318e73449c01489bb1449b60489af04489035c9712349bf1389ba1349b50389ae0348e025c93023c89e2309c224e89e2429a723a9712366801295c512134c02927d021 13 8191 6 63 11 2047 24 16777215
def cc_23_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xf66f40e83dc3d03b47b40b01b00ac1ac09c48467837807807806c34c83853803803803802452402402402400c6003000 0xa2045e9f445da2135e9f635da2134ea203499f93429f7341a1f25ea1e25da1c25c8fa2598db255a1b252a1a251a1925091e23989f231a1615ea1515da1415c769159726155a11152a10151a0e1507c213d71a135a0905ea0805da0705c44c059400055a02052a010519ff0504b603d3f40359072449de1249cc0249ef2386d31349cb0349ee2389dd1343a10349fd35c9fc25c9ed2389fb1509dc1349fa0509ca0349f835c0033540033449f02389df1349cd0349f034c8cd2349e81389e31349da0389d303494034c8d634488e24c90724c9ef1409ee0409f034a9ed34699c23d8d62357811396fc1314680393d103188623c9e71289e21249d90289d20249e82389e723470e1349d80389d10349df24c6c923c9e31289e21249d70289d00246d73407801486fb140 12 4095 6 63 11 2047 24 16777215
def cc_23_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4f90c62c5b02c0b02c09d6709c2709c21678de05a16058160581154411044110441102d88320008 0x8e73549212388a32308a324a9c2246a1d23e9fc2327c512d71d1254b902d3f70258e025ca1715ca12150a0c05ca050506d445ca1815ca17150a0b05ca04050a0f35ca1325ca1225072915ca0a05ca030507c424c71c24471e144a0f34e9fb3429202398a12317c413d7ed1354b803d3f60353a245ca0d15ca0c150a0b05ca0a050a0035ca0625ca05250a0415ca0315040105c4b714c3f51443f8044a0034e9fa34291f2398a02317c313d71b1354b703d4e2035 10 1023 4 15 11 2047 24 16777215
def cc_23_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20c20c20c20b8585a8218017466866806806806806805e55e05e05e05e05455405405405405404a54a017a0e40c1006 0x40634ca3e24ca3d240a3c14ca3b140a3545e9f545da3835aa37359a213569f5351a21346a363458e224da47249a462458f724194123d8d823572e14da45149a401457631417821396fd13140804da3f049a3a0454460414690393d20319fd3449f83548e025c88825072915c6d415040105c3a20508862388cd2346c913870e1343970383df034890340a3313ca32130a3103ca300306cc14ca2e13ca2d134a2c018a2b01439c04ca2803ca27034a2602ca25024a3845ea3745da204559f3452a36356a20355a3534e9f334d9222498a424193b23da34239a2f2358892317c614d71f1457bc13da2a139a291356d81314ba04d3f90454b003da24039a230353a803100335ca1d25ca0f150a0005000335c88845ca1d25ca1815ca13150a0d05ca06050 12 4095 5 31 11 2047 24 16777215
def cc_23_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x50a14282d50a142850a0280 0x236522525928a4a2494920a29201239634ca4449948690290826520840 7 127 3 7 10 1023 23 8388607
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_82 (Nat.sub p 2624)) (cc_23_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_23_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_23_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_23_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_23_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_23_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_23_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_23_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_23_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_23_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_23_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_23_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_23_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_23_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_23_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_23_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_23_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_23_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_23_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_23_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_23_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_23_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_23_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_23_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_23_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_23_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_23_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_23_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_23_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_23_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_23_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_23_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_23_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_23_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_23_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_23_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_23_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_23_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_23_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_23_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_23_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_23_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_23_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_23_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_23_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_23_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_23_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_23_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_23_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_23_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_23_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_23_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_23_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_23_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_23_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_23_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_23_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_23_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_23_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_23_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_23_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_23_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_23_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_23_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_23_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_23_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_23_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_23_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_23_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_23_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_23_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_23_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_23_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_23_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_23_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_23_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_23_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_23_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0xa4825149049292014524024a3a4934749168e8a4d20a4ca414814821329042051d145a3a0934769328ed2051d94ca3b281474114005a7d11c5ea238bb446d5a88da7511a39a302794604c28c01e518030a2346b4564f28ac9a515818a2b0294464e688c9ad1283ca2506944a0b289412511839a2306a002d2e7fda74ffb499ff4bd3fe9768751f4ffa5c9ff4a53fe9467fd2850b95ca172a13fe57a7fcaecff95ca124b94249427fca94ff951a0f69d3fe542828ae505150a0a0b94141427fc2f4ff85d9ff0b940697280d2850195ca032a13fe14a7fc28d0034e9ff0a0002d1e7e9ae4fd25c9fa2a13f41427262b4fc35c9c98ab392d7a725aece4b4e9c969b3928ea7251ccf6b4a9ee2813dc1027b5a34e4a389c946d3928d67251a4f3a389e74693924ea7249cce49389e22513c44927249b4e49359dc6953ba532774204ee3469c92693ae8e275d1a4eb9389d72693920ea7241cce48389d02513a0492740144e80249c906d3920d6729a54e594c9cb081394d1a7241a000b439a9695352d266a5a44d4b469a968b38493a6a5a24dfb489bf68935252a6a4a4cd49489ba4713748d26a4a34d49459a9289366d226cda24d99489b328935212a6a424cd48489ac4713588d26b01c4d60349a908d3521166a422000a4f9a568934a512694224bcb5e9796bb2f295a5e5274bca4d99e26933c0d2671274ce23a9794992f291a5e522cbca4497947d32a932655224bc92a9792533228d26441a4c824e97925131a532634a24bc92697924b2f2492619264c324498625130c4925e4154bc8299824693044d2605274bc82897c2992f85125f00c4be01497904d2f20965e412000a4b9616bb2e64e25cc9a4b98389730692c2d465bd1a4b793496f0692c293a58524cb095d9682992d05125a00c4b40149612a32c2176588264b10449620592c409258428800a4795f4b9286d5a5752e4a1b559434bd28697650d274aa94c9552812aa132554204a1a4694347d2a0d325409c4a803894347b2864a6529244a524094a05929408250c92ca1829944491288902510964a212094304a00290e4922f49f23893e26927c0d24922949235e9246b526e5724dca849b85c9370a1248d5a4c89c4991349320712640d2491a949734492e28925c1124912f49225292a0312540524909cc9213592605924c0924901cc9203500147f1d316a47dae48f95091f0a11d315a46d2648d92891b0511d2d6a3a5ab474b4e8e969b212d2a450a048a04090968d2224f24441e484a3690e26121c0c24251ac860189092732140b24241cc74b4c9074692008f2400a448212c900289200122404964800448e94bd1f64a23ec9247d8288fb0491d296a3a52b47c34c8e94a51d291a3a51f4749298f06991e48f23c0164780208e924b1d20a63a9a647623c8ea2591d44823a412800a3b8e36891c652238ca24718488e308914d17a29a2d46e25c8dc2b91b85423702e46e0508a68ad14d14a365a445335e8d46991a88e23509a46a0348a66a519e93233d1e4679288cf05114c96a335a84532568a647d14c8e6298a745314d8c625918c06230ca54619468c325d14c532298a14531418bb69d17a8e22f41a45db428bb47314c5022e02645c0408a609d14c1362d09645a0188b129516251a2c49745304c8ae29915c502298214530418a769d1528e22a49a453b428a747314c1000051bc2845a8a06b9140972280a84500508508ad136d1226d2244d94489b0890a0d7a141a944b24c89629912c132141a344924c892281124102141a2c483488504bd1149322289444512488a0511140921412d4442508504ad1048f2208944411248820511040921412942824e85049b0a08fa1f52642823d8502550a04a61e11a43c03487349d0e690a1cd1d43a03c87346d0a04a2140934281258696950da9321b420434b4686947b0d40c21a51ac281248662510cc492140154280298624690c44d21752742ea4285d4750bc4f21751b42802885a0310b4052140134280258516950aa93215420428b4685147b0a40c21451ac2802400146707ad261292e42525084a0b90941420f5a2c22a4c84548908a0a21141241ea4983d48b07a1260f9a641f34083e49907c9020f42280094f8264bd04c976098ab41aa3883546906a0e20d41a41314e82628d04c4fa0b9a441734082e07905c0c20989b41312e8280990501120a01e41403482603304c054004a5c0035e8006bb000d72001a940035181f26d000d420712e40e2508004bd0009760649b40025c8166b902cd42001294002518004a1022942044ae40014e80029301697202d2840595c80b2a100017a0002ec0005c8046b9008d420112e4022508000a5000146004a740005000128eff6d41fed2e3fd95c7fb0a0f90959fe4ae3e42557c82bcf90575f20a73e414d7c8298f90519f20a2bf794c7ef080fda519fb4993e41447c827cfd2531fa4a23e413d7e6480fcc101f90a33f212a7c8278f904d9f80a63f01447c826af904d1f20973ed9447db278f904b5f58a63eb1447d6278fac4d1f200d3e40197c8030f9e131f3c223e783c7cf068f90059f200abe494a7ca480f94531f24a33e4014001286f09169f0d2e3e19507c30a0f09159e11af3dea387bd468f7a0e1ef41a3c235a7846acf6e8e1edd1a3db8387b7068f08d49e1126bd99407b3080f08915e111d3d834c784472f50d29eb0a03d60407a868cf524c1ea4183d4235784470f088d9e111abd213e784468f44491e10af3cd23479f248f34511e74923cd12c79b248f34051e10a93cba38797468f080e9e101cbc894e792268f244b1e44a13c203878e250f1c491e101b3c2035785694f12531e24203c2b4678527af0c0c1e149abc203400127ee61179dfda43bfa4477f088e61149cc1a4bbda3477b068e60d05cc12d3bb3507764b8eec141cc12b3b9a34773070e60939dc1a43b804473049ae60579da89e3b513476a030ed4051cc0ad398156764278ec84d1d900c3b20147302a4e60519cc09f39813d758294eb8901d70a63ae04075828ceb40a1d609f3ac12a730278eac921cc09b39813574b69cea24d1d441a3a5b4274e248e9c091d2d18ba603474b27ae604d1cc0973a393c747268e60069cc00cb9e34e742470e844d1cf1a139e23973f248e788c5cf51c39e13d730030e720f1ce41a39801673002ae62529cd12039a14c73128ce64491cc49f398014001276e01179c022d393b5c7274b8e4e941c9cae39385c7270a0e01159c891c391234722070e440d1c022939034c7006b4e36d41c6d2e38d95071b0a0e00d59c0126b8b828717048e00905c55a638023d712280e24101c011ab8814c7002b4e16d41c2d2838595c70b0a0e00559c209238402870027ce0a4d1c140c380139702490e04911c0026b8004100126edfc511ac62f37d3486fa488df4111ac62937c1346b1692dea8d1bd41a358b416f3288d62979bbd22377a3c6ef048d62949bb4a6358a466eb298d62915b71a7373a386e7068db8d09b941236e2316e2248dc40a1b709f36fa386df068db84f5b751c36e03d6b1488d62579b652235895a6ce6a0d9c971b39283671506d2480da4531b389a36705c6cf268d9c141ac4ab36394c6c7278d8e4d1b1c963638186c7028d62549ac4a7361b486c3088d62535ac49f35e9446bd078d7c4d1af4183589366b125cd70911ae11e35c0246b125ad66911acc1e35a1346b3068d62065ac40a8009336ad498d5a4a1ab41434135a6826acd04d39aa094354028682684d46d21a8da23518486a3088d04979a792634f24469e050d3c091a092d3412566824a4d04939a65a634124a696098d2c101a0923349828693048d04909a08ad34735068e4b8d1c141a08ab34524c68a468d140e1a08a7343b40687490d04509a0814b41a48683480d0409400497b3f34467e488cfc1118cdaf319b52633694cf29319e426319b466334bcce85119d09e33a0146334a4ce0d219c09e338014633494cdc8d18cd23319a3e63347acd28d19a41a32e24e65c484cb88e99941e32e236662460cc40819709332fa3865f058cb84959751c32e025633478c665799651e31995a6506b8ca0d419512032a14c650258ca0171944963280506332acc9653192ca232581864b028c665499249232292c647258c8a0e19141a31994e642030c840518cca531994663c690c789118f51c31e23c633284c664d98cc9731aa3c637258c6a1318d42231981963302a0024ad8b5a4316b4462d288c5a1218b4222e3b5e5c76b4c4cd71899a831325c6260b8c4c14171dab2e3b52621468c420e18841a2e3b4e5c7694c3c93171da4b0e2355c7690c305318602630c0405c768cb8ed09855262e3b4161324cb8ed01829a430823860a498c148f18351c30512860b470c140a171d2d303a50607470b8e959811243022385c749cbfad217f51e3002385fd250bfc8e17f4142e3a425fa490bf48c171caf2f8b405f7460be25117c49e2fa2305f1258be48c17c40a2e39525ea680bd44f17b5182f512c5eb460bd405171ca52f32405e6460bcc4f171ca32f23405c725cbc4d2171c94aefb485df680b8e0f971c1eaed93c5db030baa529754a32ea93e5d7030baa4c97540cae383c5d2690ba4d0171c192e38315c829cb9a4d1734962e41425cb258b904e97209b2e412e5c706000249d709a22e12445c2288b84111519af2a3352546694b789316f0a62de04c54668ca8c9696d9a82db25c5b62b8b6c1415192b2d92345b2268b640e1519272d8348546484b58d016b09e2d603054646cb50d216a09e2d403c54646ab4c521518af2d014c5a0288b404b16800c2d00145462b4b3c941518ab2cc14c598288b304f16600c2cc0145462a4b2a9216551c2a314e54629ab208d16409a2c803458749cb0e90961d1d2c593c58b078b0e8d96211c2c402c58724aa8c531608a22c113c582030b04051518a52bf94057f260a8c519518a2ab894a579480af25315e4202b8946576248aec0a15c49f2b8932572460ae40815c4932a314456c298ad84b15b00c2b6014546284a8c4f95a4a62a313d54625caca5115949e2a312d562298ac45115180d2a301955e468abc4d1559272ab242556474ab44f15591b2ab12d557470aac4955180c2a984c553088a8c0595180aaa394a54e480a9c53151ca32a612454727ca8e4c951c952a423054724ca8c05000491a99b495404b8a80941500ae2a015053368aa769314ed2229d92853b248a669254cd22a999495346b8a68d414d12e29a25053328a00213d470af28e15d51c0aca568e14ad1a29593852b268a381394702328e03e524690a48d014909e29213051c06ca3e53147ca228f93c51f268a380b94701328e01e0010969ead793d5aea7ab5c4f56a49ead454541b27ab505124b8a249413d52f27aa5d50f06c9ea971431ae2863504f54a49ea9453d528282a5c5054a0a0a571414a827a95e4f52ba9ea5713f9ae27f3504fe4b89fc9413d4a927a9514fb02c9ea5413dd2827b95c4f70a09ea1393d4248008474f06a09e09713c0a827805c4bc2ac9dc1712f0aaa5e05e4bc0ba9781392f026a5e04c4bc08c978115390a62720404e208c9c40c92f02225e03e4de0989bc1112f01ea6da404db0809b21193641525e03c4bc06c9aa1313542225e0354bc0689780b9338262670444ce07899c0d12f016a5e02c4bc04c98e13131c2226383c4c70689780953112026214c4c208c9840492f01225e01e4bd08897a0f12f41225e01d0010868d71692dd2e25b9504b70a08d71591adaf258a384b14689624e12c49a235b5a46b6ac9568e12ad1a2559384ab2688d6d491ad26a539404a70808d69151ad1d25234c46b472938d29280a025004049c68c93a4c12741824e23546b4708d68d91ad1aa4c03e46b468926d2124c9a24a2384930308d6525245a423594148e47091c8d11ac9d23593948b02c8d64e12209424412446b26c90c4c11ac9aa3da4a4822989041011ed2323f92447f0308f68f91ec96a3e03047b24a8d64d11e09223c02846b0bc8d88d11b09c2399244730508d81111c09223802846c0588da4911b41423601446b0a40020fd02a2f2333484664888cc51102a292053494624688c44d1029a0a2fb4845f28881493502922a0515a4596a08b2971164a82051564564688ac4e1028a7229b484534888145350282f22683c44d06889a0b11341220505a40a0ac88e0f111c1a22382c4470488141490282320503e40a07a8761290fd2021f94c43f0808761190f41421d83e43b0548140f10e52420503640a06a856d390d09a21a03442b6848624910c412215a3142f0688564f50ac9aa1613442b07a8140d10a52220502e42607884c0d102816a0cb4e4224708440d1065a120ca3941f0488328c50711c20e03441927a8348e10641ea0502c40a04c82a0f10541a20502540c094820901040a620804040c08c81c4910301f20601240a0488140780041d9eac5e3d58b4802d710052e200a504012b88025410042e1eac563fc4707f88d0ff09c1fe1343d58a47f4d30f55ad1fab503f54b87ea540fd4281eab563d549a7e24a0fc4921eaa413ef6987aa8f4fb0a01f60403d546a7d28e0fa51a1ea94d3d52827ca4d0f940c1ea9393e32987aa4c4f84261ea85a3dc6a07b8940f70ae1ee0503d50ac7b2490f64141ea83e3d60687ac0b0f541c8008373d3088703178f3da41e7a443cf288703148f341a1c0b493ca4687944d0e05a09e3b483c7288702934f14261c0a453c3088702578efca21df93c3bf248702548ef4261c09463bb098702514eb1a71dba383b7268758d08ed4921d62313b34707584f4ec0921d80283ac07c75a8e0eb49a1d603d381288702178ea4a21c085a39e6a073c970e79281cf15c39e2a073c140e7d201cf94c39f08073c0d0e042b1cb84c39707872e0d0e5c161cb824397038702148e04271c9b48393488702134e041f1c693c38d26071c080e34221c08363882787104d0e24121c404438105c702098e040f1c1144382278704490e040e80083337d4986fa4a0df4141a735a34e6ac69cd38de0941bc02834e6846e6d20dcda21b994837328869c978db9261b724436e2506dc490d392d1a725634e4a469c938da5a61a724a3662986cc500d39231b192836324869c908d389c9af94c35f03069c4c4d38949adb4835b68069c494d382d1ab3503564b86ac140d382b1a924c3524686a40e0d38271a7b4034f49069c108004179a534434a488694510bedaf17db522fb69468a930d14a617db462fb47a682d20d049e17da352fb2bc678110cf01e19e0242fb2a4670d20ce01e19c0242fb29466c8d0beca317d93e2fb27a6628d0cc49a19224e3244846488e8cb49e19223632b470648494ca11819402032404c64a8e0c94961920252fb2785f6178c849e17d85a3186b8630d40c60ae18c150319480632530c642018c02c2fb0ac626130c4c2218982c3130485f6148c349c18693430e24861c0a0c341617d84e30a058614090bec2517d846304690608510c151c18213c2fb0845f60d8bf8a617f1442ff0785fc0f0bec1717d8262fb03c0020acbd5a417ab442f52905ea510bd42213fb5e27f6b45dcd70bb9a817725c2ee2b85dc5409fdab13fb522e94685d24e0ba49a13fb4e27f6945cc9309fda497223527f6905c0530b80a017004c27f68c4fed08b752613fb412db04c4fed00b49a416c2382d24985a48f0b551c1691282d34705a40a09fd2d167a502cf4704fe958b312416623827f49c58ad20b151e1642382c525058c8e0b141413fa422c2690584d009fc9f13f93d2be27857c060ae52515ca462b947c574060ae51913f93c2b669056cd009fc9913f9312b302c4fe4c0ac1a415823c27f25254cd20a991e155a382ab25854c530a989e153a382a725854c0609fc909512482a24605440809fc2f14ab4029526053a8c0a741014a8442950785328c0a641014a82c29646052c080a540a13f85228b6805164c0a2c1e147a3028f0405160b0a311814602028b0284fe128a192014323028627850c0809fc23141b402830604fe0b8a01a414023c27f05200209c9e9a213d24427a2884f41107b9af0f73521ee6944e89309d0a613a04c1ee68c3dc8f49bda413793c26f0783dc8d47b8ad134b502694b84d25409a42e0f71562654684ca4e09941a0f714e2636903dc50897da012f93025f0783dc4d896da412da3c25b0783dc4d4964240f705e2530984a611094c161298242530383dc168945280f705624b09849611092c1e12582c24b0483dc148921241242381ee09c3dc13490d1a12193424306846c9388d92111b23a23e27847c0f08d91b11b12d23a4704740b08d89291ba3823725846c0947b8261188442310784620b08c4120f704a22e08045c0c07b8230f70452200944509008a0a611404022008c44a4908941411003e2200644428c0884101100261ee08843613086c1610d82421b0383dc1087b81f10c04c1ee07a42c8f07b81710984c2130883dc0b48411a10803420549c40a9088151d10603c20546c4128e08241610292520505a40c8e0814128f702c1ee04c402130804220f70251f40943f89007f0a60fe0401f408c3f24907e4140fa03e1f40643ec8c07d0130fa0121ee0483dc0787bc220f783c1ef0483dc074004118b8a5a1e96a03d29707a4280b8a561e64683cc0e05c5270b8a421714743c2d00784180b8a361712bc3b653076ca20ed93c1db2682e25685c4ab0ea94c1d52883aa4f07549a0b895217129c2e25347441b0b894c1ce27839c4d05c4a50e613017128c2e25146f4a50e32401c629838c1006f4a30e19241c305037a4f86f4990de92a1be46037c0806f4930b89441ba2783744d05c4a10dc13817127c36a5306d4a20b893d1a72943609006c0a60d80401a728c35a4906b4140d393e1a726434e4a86a1180d40201a724c2e24f0690a60d21441712742e24d8680a60d014417126a33c0b85c49a0cd94c19b2882e24c86601e0cc0241710bc3185306309a0c983c1930483181106401e0c802418c07831a0f0634120c60241710a430653060c9a0c383c1870483060f06101e0c20241830482e21285fc980bf83c17f0482e21185ec9c0bd84c17b0682e20f85c8a60b91341760782ec0905c8220b983c1730482e40905c41900081f0e04bc2d89105b11e0b61240e04a42d28f05a49207024a0e048c1c08f8591220b21240e04641c056857da80afa5c15f2a01c05585711a0ae1380e029c2b4910380a10ac23c0e02742aad00554980701361522982a44d0380970a7a4414f4781c04b43802f0a484c1490882920f05241a07005a0e00ac28613050c220a183c1430681c0148504a207004e0e009a25e5384ec9a09d92c13b02825e5084e09609c01412f27425e4d84bc9709993413302825e4884c09a09812c12f03a1c01304b01e0960340e00942540c038023070045118094248900490a609204011808c2424904841408c03e1180642300a84711808e02011804c2320f04641208c01e0e008822a0f04541a0700421130701c00f8440260880440e007a1fe12842d2008594c10b0801fe118420920840280ff07c1fe0c83fc15081a301030401fe0984001e0800240ff03c1c00f03f02607e0440e00741f44b03801b07b84c0f70881c00d4398a70791340f22581e4050398a107792c0ef0281cc4e83989b07312e0ea2681d4050398910739340e72581cc0743801a07184c0e30881c00c83801307001e0010361129782252d06bb5c0d76a01ae97035d2806b95c0d70b8112958348a60691440d22781a44d022529066a380cd46819a4d03341a044a4e0ca2781944d022525044a460894841128f82251d060b480c16801824f03041e044a360be29817c5102251905e12c0892b416ed402dd2e05b9500b70a01125582cd1a0599380b30701125382c12205812c08928415a8f02b49604493a0a96801524c02a4180449360a7058112168289a805125c0a22a01441402242b04ea3409d27013a1002741c04484e0994881325302641604484209547812a4d02541604483a0906801204c02401804802808906c11a1302341a04481e08a0981140d02240c80081708708800497820d22041a3c0832480049482011e0401240024940fc1300092303e02400247c0f29101e4920012320770880045781cca203993c0732480045481bd2203793c06f2480045281b09c03604c00228c0d24c01a41200113e0654780ca510194920011320630580044981841600112505029c0ba4d01749602814205b2580a04e81409b02812e0572680a04881501e02a02405003c0a24d01449602801d0022480041781349200105a0426b8084d401092e0212500422a008414010d2002194c0430800840500082b01d84c03b0880760f00ec1a01d82c03b0380041480cd1c019a340332700660e00d09201a0280330280041380b81e01703402e05805c070008250010460284880505100a49a0141240020840040f80891e01113c0232580444900081d00d34801a6800344c00681800da3001b0400340500081b00a84c01508802a0b00540e0010320102980205100409e00813400205c01a9100351e00102d0080980101100201e00403400203c00651000c9e0019240030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 2636 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 160 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_5 : treeBlockF 160 192 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_6 : treeBlockF 192 224 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_7 : treeBlockF 224 256 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_8 : treeBlockF 256 288 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_9 : treeBlockF 288 320 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_10 : treeBlockF 320 352 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_11 : treeBlockF 352 384 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_12 : treeBlockF 384 416 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_13 : treeBlockF 416 448 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_14 : treeBlockF 448 480 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_15 : treeBlockF 480 512 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_16 : treeBlockF 512 544 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_17 : treeBlockF 544 576 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_18 : treeBlockF 576 608 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_19 : treeBlockF 608 640 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_20 : treeBlockF 640 672 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_21 : treeBlockF 672 704 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_22 : treeBlockF 704 736 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_23 : treeBlockF 736 768 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_24 : treeBlockF 768 800 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_25 : treeBlockF 800 832 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_26 : treeBlockF 832 864 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_27 : treeBlockF 864 896 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_28 : treeBlockF 896 928 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_29 : treeBlockF 928 960 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_30 : treeBlockF 960 992 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_82 : treeBlockF 2624 2636 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nj_23_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_4 (fun _ h1 h2 => treeBlockF_at nb_23_5 h1 h2)
theorem nj_23_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_5 (fun _ h1 h2 => treeBlockF_at nb_23_6 h1 h2)
theorem nj_23_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_6 (fun _ h1 h2 => treeBlockF_at nb_23_7 h1 h2)
theorem nj_23_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_7 (fun _ h1 h2 => treeBlockF_at nb_23_8 h1 h2)
theorem nj_23_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_8 (fun _ h1 h2 => treeBlockF_at nb_23_9 h1 h2)
theorem nj_23_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_9 (fun _ h1 h2 => treeBlockF_at nb_23_10 h1 h2)
theorem nj_23_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_10 (fun _ h1 h2 => treeBlockF_at nb_23_11 h1 h2)
theorem nj_23_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_11 (fun _ h1 h2 => treeBlockF_at nb_23_12 h1 h2)
theorem nj_23_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_12 (fun _ h1 h2 => treeBlockF_at nb_23_13 h1 h2)
theorem nj_23_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_13 (fun _ h1 h2 => treeBlockF_at nb_23_14 h1 h2)
theorem nj_23_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_14 (fun _ h1 h2 => treeBlockF_at nb_23_15 h1 h2)
theorem nj_23_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_15 (fun _ h1 h2 => treeBlockF_at nb_23_16 h1 h2)
theorem nj_23_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_16 (fun _ h1 h2 => treeBlockF_at nb_23_17 h1 h2)
theorem nj_23_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_17 (fun _ h1 h2 => treeBlockF_at nb_23_18 h1 h2)
theorem nj_23_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_18 (fun _ h1 h2 => treeBlockF_at nb_23_19 h1 h2)
theorem nj_23_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_19 (fun _ h1 h2 => treeBlockF_at nb_23_20 h1 h2)
theorem nj_23_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_20 (fun _ h1 h2 => treeBlockF_at nb_23_21 h1 h2)
theorem nj_23_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_21 (fun _ h1 h2 => treeBlockF_at nb_23_22 h1 h2)
theorem nj_23_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_22 (fun _ h1 h2 => treeBlockF_at nb_23_23 h1 h2)
theorem nj_23_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_23 (fun _ h1 h2 => treeBlockF_at nb_23_24 h1 h2)
theorem nj_23_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_24 (fun _ h1 h2 => treeBlockF_at nb_23_25 h1 h2)
theorem nj_23_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_25 (fun _ h1 h2 => treeBlockF_at nb_23_26 h1 h2)
theorem nj_23_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_26 (fun _ h1 h2 => treeBlockF_at nb_23_27 h1 h2)
theorem nj_23_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_27 (fun _ h1 h2 => treeBlockF_at nb_23_28 h1 h2)
theorem nj_23_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_28 (fun _ h1 h2 => treeBlockF_at nb_23_29 h1 h2)
theorem nj_23_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_29 (fun _ h1 h2 => treeBlockF_at nb_23_30 h1 h2)
theorem nj_23_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_30 (fun _ h1 h2 => treeBlockF_at nb_23_31 h1 h2)
theorem nj_23_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_31 (fun _ h1 h2 => treeBlockF_at nb_23_32 h1 h2)
theorem nj_23_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_32 (fun _ h1 h2 => treeBlockF_at nb_23_33 h1 h2)
theorem nj_23_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_33 (fun _ h1 h2 => treeBlockF_at nb_23_34 h1 h2)
theorem nj_23_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_34 (fun _ h1 h2 => treeBlockF_at nb_23_35 h1 h2)
theorem nj_23_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_35 (fun _ h1 h2 => treeBlockF_at nb_23_36 h1 h2)
theorem nj_23_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_36 (fun _ h1 h2 => treeBlockF_at nb_23_37 h1 h2)
theorem nj_23_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_37 (fun _ h1 h2 => treeBlockF_at nb_23_38 h1 h2)
theorem nj_23_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_38 (fun _ h1 h2 => treeBlockF_at nb_23_39 h1 h2)
theorem nj_23_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_39 (fun _ h1 h2 => treeBlockF_at nb_23_40 h1 h2)
theorem nj_23_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_40 (fun _ h1 h2 => treeBlockF_at nb_23_41 h1 h2)
theorem nj_23_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_41 (fun _ h1 h2 => treeBlockF_at nb_23_42 h1 h2)
theorem nj_23_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_42 (fun _ h1 h2 => treeBlockF_at nb_23_43 h1 h2)
theorem nj_23_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_43 (fun _ h1 h2 => treeBlockF_at nb_23_44 h1 h2)
theorem nj_23_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_44 (fun _ h1 h2 => treeBlockF_at nb_23_45 h1 h2)
theorem nj_23_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_45 (fun _ h1 h2 => treeBlockF_at nb_23_46 h1 h2)
theorem nj_23_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_46 (fun _ h1 h2 => treeBlockF_at nb_23_47 h1 h2)
theorem nj_23_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_47 (fun _ h1 h2 => treeBlockF_at nb_23_48 h1 h2)
theorem nj_23_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_48 (fun _ h1 h2 => treeBlockF_at nb_23_49 h1 h2)
theorem nj_23_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_49 (fun _ h1 h2 => treeBlockF_at nb_23_50 h1 h2)
theorem nj_23_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_50 (fun _ h1 h2 => treeBlockF_at nb_23_51 h1 h2)
theorem nj_23_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_51 (fun _ h1 h2 => treeBlockF_at nb_23_52 h1 h2)
theorem nj_23_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_52 (fun _ h1 h2 => treeBlockF_at nb_23_53 h1 h2)
theorem nj_23_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_53 (fun _ h1 h2 => treeBlockF_at nb_23_54 h1 h2)
theorem nj_23_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_54 (fun _ h1 h2 => treeBlockF_at nb_23_55 h1 h2)
theorem nj_23_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_55 (fun _ h1 h2 => treeBlockF_at nb_23_56 h1 h2)
theorem nj_23_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_56 (fun _ h1 h2 => treeBlockF_at nb_23_57 h1 h2)
theorem nj_23_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_57 (fun _ h1 h2 => treeBlockF_at nb_23_58 h1 h2)
theorem nj_23_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_58 (fun _ h1 h2 => treeBlockF_at nb_23_59 h1 h2)
theorem nj_23_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_59 (fun _ h1 h2 => treeBlockF_at nb_23_60 h1 h2)
theorem nj_23_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_60 (fun _ h1 h2 => treeBlockF_at nb_23_61 h1 h2)
theorem nj_23_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_61 (fun _ h1 h2 => treeBlockF_at nb_23_62 h1 h2)
theorem nj_23_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_62 (fun _ h1 h2 => treeBlockF_at nb_23_63 h1 h2)
theorem nj_23_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_63 (fun _ h1 h2 => treeBlockF_at nb_23_64 h1 h2)
theorem nj_23_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_64 (fun _ h1 h2 => treeBlockF_at nb_23_65 h1 h2)
theorem nj_23_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_65 (fun _ h1 h2 => treeBlockF_at nb_23_66 h1 h2)
theorem nj_23_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_66 (fun _ h1 h2 => treeBlockF_at nb_23_67 h1 h2)
theorem nj_23_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_67 (fun _ h1 h2 => treeBlockF_at nb_23_68 h1 h2)
theorem nj_23_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_68 (fun _ h1 h2 => treeBlockF_at nb_23_69 h1 h2)
theorem nj_23_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_69 (fun _ h1 h2 => treeBlockF_at nb_23_70 h1 h2)
theorem nj_23_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_70 (fun _ h1 h2 => treeBlockF_at nb_23_71 h1 h2)
theorem nj_23_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_71 (fun _ h1 h2 => treeBlockF_at nb_23_72 h1 h2)
theorem nj_23_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_72 (fun _ h1 h2 => treeBlockF_at nb_23_73 h1 h2)
theorem nj_23_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_73 (fun _ h1 h2 => treeBlockF_at nb_23_74 h1 h2)
theorem nj_23_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_74 (fun _ h1 h2 => treeBlockF_at nb_23_75 h1 h2)
theorem nj_23_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_75 (fun _ h1 h2 => treeBlockF_at nb_23_76 h1 h2)
theorem nj_23_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_76 (fun _ h1 h2 => treeBlockF_at nb_23_77 h1 h2)
theorem nj_23_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_77 (fun _ h1 h2 => treeBlockF_at nb_23_78 h1 h2)
theorem nj_23_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_78 (fun _ h1 h2 => treeBlockF_at nb_23_79 h1 h2)
theorem nj_23_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_79 (fun _ h1 h2 => treeBlockF_at nb_23_80 h1 h2)
theorem nj_23_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_80 (fun _ h1 h2 => treeBlockF_at nb_23_81 h1 h2)
theorem nj_23_82 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_81 (fun _ h1 h2 => treeBlockF_at nb_23_82 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 2636 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := nj_23_82
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccc33333333
def s_24 : List Nat := [0x4444444411111111, 0x33333333, 0xc0c0c0c03030303, 0xcc00cc00330033, 0xcccc00003333]
def g_24 : Nat := 0x404044411111333
def ep_24 : Nat := 0x40000002220000004000000020040404000000020000000000000000000404044411111000
theorem epk_24 : ep_24 = edgePack 0xcccccccc33333333 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_24 : KnownBin bds_24 := by intro b hb; simp [bds_24] at hb
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccc33333333 &&& b.1 = b.1 := by intro b hb; simp [bds_24] at hb
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_24] at hb
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x860c30218108180140020010008003e09f00f807813c01d82e427203805b82dc06e0370190ac806403105784bc05c0ad040d8001 0x1f46838480741e0d834172782c4c05026098440e058208d0341e071240d2401e8c03026058440a078120d0189a03a3805460068d0091852b4fa169740d1e65a1cb24f934972491e4521c823f8f477188ea251bbe2367a466ec53dd4a5b71476d286c84fd8c9daf9375c266b64bd6895ab1295524ea448ce8909c84f380966211ca8219103f210763c0dc68198c82f180562a09c48118881f080360805c04098001f 13 8191 6 63 10 1023 19 524287
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8246902405f5705c1705c1705c1705c1164411044110441102d8a120880200801c4610541004001 0x884ea09367e4b9f122200641811a292a7246988fa5a32944f6413a8c4da29357a4d1e12e764b4782904085bb5c6cd41aa5c68941995c64541804c5e111703c5a0d1602c560907124524c121241c4812124509113a384c8d12938464d10130 10 1023 4 15 10 1023 18 262143
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x84405d6e16cb45a0c95628540a045a04f2712d9448439188c052280d06030180c0281001 0x23920968c2f13cba4d2ba3c768c2392c924d2c93ab04dab92e764b5e23c768e2a14ca65122134864921124a090209249e10201247e4d268288e4924934924d239307e4b21930840c20018 9 511 3 7 10 1023 18 262143
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0ae687610806007c5f0749c1701b16c1b06c1a14dd3048502401003c4f0384d11d852140410c403 0x10c923f8248047cfc8c9b0969f1252905a40096212742a428447cf68f60c9f2c93982265024c5f4983592d6024a500b47c12bda3c79468f0921dd2228a30502409e481d1ae39b50724b8e294138903805c6f0a0ce091b098330244d240ce081989a35a446a470d28d130903403865068b24e1209824a3449460c4931852030234 10 1023 4 15 10 1023 19 524287
def cc_24_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x80401f2f878afd70b8552a1509a4c261228940a00c8603012c82391886c3011080080000 0x872690c4d215224fa389e4693a4e2709a4d8389a069305225ca24aa4c944891c8d211a2239308e46d088d63494a4121844711653228a04012043240fe081f89843924860488e8f1b11e24934 9 511 3 7 10 1023 19 524287
def cc_24_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdcc9200 0x8846946482911c51234 4 15 2 3 10 1023 19 524287
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_24_5 (Nat.sub p 160)) (cc_24_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_24_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x1d3e8a38a34828a3401d2c07479a8e26a349a4e269349a0e2683401d0e5d4897510064f9493252440192c06470190c063f018ee36368d4a4063a8a5322940018ddf64e8649218247d909f63e7d4f9f5327d4c5fa3e7f091fa327d4c006367b8f00633798d1de4877910054f0152dbf5c6fd41be5c6f941bc5c6f14005470150db130659119638658d19438670819934650d0053f014ed824c609018234014dd753c5d4d00533014bc052b574e95d36574b805290149d4d4c5351005233b9293e404f100ee464d0a0ee3e3b8c8ed3d494d0ed3a474c0ed363b4d4f93a424c108303e4d900183e4b8f9223b4d0ed2e3b4b405210113c044b32d70cb5032970ca5032570c9500111cac4c2b110ac3c2b0d0ac2c2b0900443294c08e44238e08e34234e09124234d0043f010ec81301f8d004371b0f071201b0d00433010bc042b164f059300109c4c4c1311004230107c4234098c039240d480244c09110243c090d0041b058e01934058c00417038d00a300104c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 166 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 128 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_4 : treeBlockF 128 160 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_5 : treeBlockF 160 166 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nj_24_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join nj_24_3 (fun _ h1 h2 => treeBlockF_at nb_24_4 h1 h2)
theorem nj_24_5 : ∀ i, 0 ≤ i → i < 166 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join nj_24_4 (fun _ h1 h2 => treeBlockF_at nb_24_5 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 166 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 166 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := nj_24_5
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def g_25 : Nat := 0x1515155715551777
def ep_25 : Nat := 0x40022000000042000002220000004200400060040404020400060010101002100012221515155415551444
theorem epk_25 : ep_25 = edgePack fullMask g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 8, g_18), (m_15, s_15, 8, g_15), (m_20, s_20, 7, g_20), (m_21, s_21, 8, g_21), (m_16, s_16, 7, g_16), (m_23, s_23, 8, g_23), (m_22, s_22, 8, g_22), (m_14, s_14, 6, g_14), (m_24, s_24, 7, g_24), (m_13, s_13, 6, g_13), (m_19, s_19, 6, g_19), (m_10, s_10, 6, g_10), (m_3, s_3, 5, g_3), (m_17, s_17, 6, g_17)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_15
  · exact lb_20
  · exact lb_21
  · exact lb_16
  · exact lb_23
  · exact lb_22
  · exact lb_14
  · exact lb_24
  · exact lb_13
  · exact lb_19
  · exact lb_10
  · exact lb_3
  · exact lb_17
theorem sub_25 : ∀ b ∈ bds_25, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xddb3e1f9ea6d31ee97534b4eb53ada89a729b687ba401780001 0x3d6f3d6e3d6d3c6b3c6a3c693c673c663c633c613c573c563c551b6f1b6b1b671b631b5f1b5d1b5b1b591b571b551b531b511b4f1b4b1b471b434a6f6a6b4a679a634a5f4a5d7a5bda594a574a557a537a514a4f7a4b4a475a431a3f1a3b1a371a33096f096b09670963095f095d095b09590957095509530951094f094b0949094709430941093f093b09370933092f092b09270923986f286b98672863785f785d285b28597857a85528532851784f284b78472843183f183b18371833b82f282b48272823081f081b081708133d6f3d6e3d6d3d673d653d633d623c673c663c653c5f3c5e3c5d1b6f1b6b1b671b631b5f1b5d1b5b1b571b551b531b4f1b4d1b4b1b491b471b451b431b414a6f6a6b4a679a634a5f7a5b4a575a534a4f4a4dca4b5a494a474a455a435a411a3f1a3b1a371a33096f096b09670963095f095b09570953094f094d094b09490947094509430941093f093b09370933092f092b09270923986f286bc8672863c85f285b78572853c84f884d284b2849c847a84528432841183f183b18371833b82f282b48272823081f081b081708139d6f9d6b3d673d631c6f1c6b1c671c631c5f1c5b1c571c534b6f4b6d4b6b6b6a4b674b664b654b5f4b5e4b5b4b574b535b521b4f1b4b1b471b434a6f4a6e4a6d9a5f3a5e9a5b7a5a9a577a563a533a521a4f1a4e1a4b1a4a1a471a461a431a424a3f4a3e6a3d096f096b09670963095f095b09570953094f094b09470943093f093b0939093709330931092f092d092b09290927092509230921986f286b98672863b85f285bb8572853184f184b18471843483f283b48372833982f982d282b28299827a82528232821081f081b081708137d6f7d6b3d673d631c6f1c6b1c671c631c5f1c5b1c571c534b6f4b6b6b6a4b674b664b634b5f4b5e4b5d4b574b554b535b521b4f1b4b1b471b437a6f9a6e3a6b3a6a7a673a667a637a624a574a564a551a4f1a4e1a4b1a4a1a471a461a431a424a3f4a3e5a3d096f096b09670963095f095b09570953094f094b09470943093f093b0939093709330931092f092d092b09290927092509230921b86f286bb8672863785f285b78572853184f184b18471843483f283b48372833782f782d282b28297827a82528232821081f081b081708132d6f2d6e2d6d9c6f9c6b3c673c639c5f7c5d9c5b3c599c577c553c533c511b6f1b6b1b671b631b5f1b5d1b5b1b591b571b551b531b511b4f1b4b1b471b434a6f6a6b4a679a634a5f4a5d9a5bba594a574a559a539a514a4fba4b4a475a431a3f1a3b1a371a33096f096b09670963095f095d095b09590957095509530951094f094b09470943093f093b09370933092f092b09270923286b286a28692867986628632861285798562855284fa84e284b284728432842183f183b18371833282f282b28272823081f081e081b081708130812cd6a3d663c6e2c6a2c662c628c5e8c5d1b591b511b4d1b491b451b41ba595a514a4d5a494a455a4109590951094d094909450941986e2862285d285a78562855284d284a28498846284538442841183a1836a82e2822081a08162d6f2d6e2d6dac6f3c6dac6b8c693c673c65ac6354619c5fcc5b3c573c531b6f1b6d1b6b1b691b671b651b631b611b5f1b5b1b571b531b4f1b4b1b471b434a6f4a6d6a6b6a694a674a65aa636a614a5f6a5b4a579a534a4fba4b4a475a431a3f1a3b1a371a33096f096d096b09690967096509630961095f095b09570953094f094b09470943093f093b09370933092f092b09270923286f986e286d285f985e285b2859285328522851284f284b284a2847a8462843183f183b183a183718361833282fa82e282b282728232822081f081b081a0817081608138d6e8d6d3c6d2c692c652c61cc593c511b6d1b691b651b614a6d6a694a656a61096d096909650961a86e286d386c2869286528622861985e285d28552852284a7846183a1836a82e2822081a08167d6fcd6b3d673d638c6f3c6e8c6b8c6a8c6734663c633c622c5f2c5e2c5d1b6f1b6b1b671b631b5f1b5b1b571b531b4f1b4d1b4b1b491b471b451b431b414a6f6a6b4a67ba634a5f7a5b4a575a534a4f4a4d8a4b5a494a474a455a435a411a3f1a3b1a371a33096f096b09670963095f095b09570953094f094d094b09490947094509430941093f093b09370933092f092b09270923286fa86e286b286728632862285b285a28592857785628532851284778462845183f183b183a183718361833282fa82e282b282728232822081f081b081a0817081608137d6f7d6e7d6b3d6a3d673d667d639d627c6f7c6b3c673c632c5f2c5e2c5d1b6f1b6b1b671b631b5f1b5d1b5b1b591b571b551b531b511b4f1b4b1b471b434a6f6a6b4a67ba634a5f4a5d7a5b7a594a574a557a53ba514a4f7a4b4a475a431a3f1a3b1a371a33096f096b09670963095f095d095b09590957095509530951094f094b09470943093f093b09370933092f092b09270923286f286b286a2867a8662863285f785e285d284f784e284b2849284328422841183f183b18371833282f282b28272823081f081e081b081708130812a45f945b3c573c531b5f1b5b1b571b531b4f1b4b1b471b434a5f6a5b4a5782534a4f724b4a475a431a3f1a3b1a371a33095f095b09570953094f094b09470943093f093b09370933092f092b09270923605f285b40572853204f284b10472843183f183b18371833b82f282b48272823081f081b08170813003f 17 131071 7 127 11 2047 16 65535
def f_25 : Nat → Nat × Nat := unpackForestF 0xc5f316ca53292c85fb184857719884f211c03f 3 11
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 fullMask g_25 ep_25 11 bds_25 (dagTraceF fullMask rootStock 9 f_25) (cur_25 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25 : treeBlockF 0 11 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 11 (dagTraceF fullMask rootStock 9 f_25) cur_25) = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 11 (dagTraceF fullMask rootStock 9 f_25) cur_25) i = true := fun _ h1 h2 => treeBlockF_at nb_25 h1 h2
theorem lb_25 : LowerBin fullMask rootStock g_25 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def wg : List Gate := [⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [15, 12]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3937069192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941264040 * 2 ^ 32 + 3937069192)) (11 - 1) := by
  rw [show canon fullMask (3941264040 * 2 ^ 32 + 3937069192) = g_25 by decide]
  exact lb_25

end PEqualNP.Outside.L_meta_123203

theorem PEqualNP.Outside.L_meta_123203 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3937069192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3937069192) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123203.table2_from_lowerBin (3941264040 * 2 ^ 32 + 3937069192) 11 PEqualNP.Outside.L_meta_123203.root_lb PEqualNP.Outside.L_meta_123203.wg 16 rfl PEqualNP.Outside.L_meta_123203.wfits PEqualNP.Outside.L_meta_123203.weval
