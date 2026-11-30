import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93384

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

def m_0 : Nat := 0x88008800880088
def s_0 : List Nat := [0x8000800080008, 0x8800000088, 0x880088]
def g_0 : Nat := 0x800080088
def ep_0 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x88008800880088 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x88008800880088 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x888800008888
def s_1 : List Nat := [0x80800000808, 0x8800000088, 0x8888]
def g_1 : Nat := 0x800000888
def ep_1 : Nat := 0x88000000000000000000000000800000080000000080000080000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x888800008888 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x888800008888 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xa0a0a0a0
def s_2 : List Nat := [0x20202020, 0xa000a0, 0xa0a0]
def g_2 : Nat := 0x2020a0
def ep_2 : Nat := 0x20800000000000200080000000000000000000000000002020000000000000000000
theorem epk_2 : ep_2 = edgePack 0xa0a0a0a0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xa0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xc0c0c0c0
def s_3 : List Nat := [0x40404040, 0xc000c0, 0xc0c0]
def g_3 : Nat := 0x4040c0
def ep_3 : Nat := 0x40800000000000400080000000000000000000000000000000000000000000404000
theorem epk_3 : ep_3 = edgePack 0xc0c0c0c0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xc0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f000
def s_4 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_4 : Nat := 0x10007000
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000
theorem epk_4 : ep_4 = edgePack 0xf000f000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf000f00000000000
def s_5 : List Nat := [0x5000500000000000, 0x3000300000000000, 0xf00000000000]
def g_5 : Nat := 0x1000700000000000
def ep_5 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400000000000
theorem epk_5 : ep_5 = edgePack 0xf000f00000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf000f00000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf0f00000
def s_6 : List Nat := [0x50500000, 0x30300000, 0xf00000]
def g_6 : Nat := 0x10700000
def ep_6 : Nat := 0x600000000000000000000000000000102000000000000010400000
theorem epk_6 : ep_6 = edgePack 0xf0f00000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf0f0000000000000
def s_7 : List Nat := [0x5050000000000000, 0x3030000000000000, 0xf0000000000000]
def g_7 : Nat := 0x1070000000000000
def ep_7 : Nat := 0x60000000000000000000000000000010200000000000001040000000000000
theorem epk_7 : ep_7 = edgePack 0xf0f0000000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f0000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xff00000000000000
def s_8 : List Nat := [0x5500000000000000, 0x3300000000000000, 0xf00000000000000]
def g_8 : Nat := 0x1700000000000000
def ep_8 : Nat := 0x60000000000000012000000000000001400000000000000
theorem epk_8 : ep_8 = edgePack 0xff00000000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff00000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0x8888888888888888
def s_9 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_9 : Nat := 0x808080888
def ep_9 : Nat := 0x808088000000008000000800000000800000080000000080808080000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x8888888888888888 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xa0a0a0a0a0a0a0a0
def s_10 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_10 : Nat := 0x202020002020a0
def ep_10 : Nat := 0x8000002000000020800020000000200080000000000000000000202020002020000000000000000000
theorem epk_10 : ep_10 = edgePack 0xa0a0a0a0a0a0a0a0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xc0c0c0c0c0c0c0c0
def s_11 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_11 : Nat := 0x404040004040c0
def ep_11 : Nat := 0x8000004000000040800040000000400080000000000000000000000000000000000040404000404000
theorem epk_11 : ep_11 = edgePack 0xc0c0c0c0c0c0c0c0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_11 : ∀ b ∈ bds_11, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaa00aa00aa00aa
def s_12 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_12 : Nat := 0x22002a002a00aa
def ep_12 : Nat := 0x8008000000008000000800000000000000000000000080008000000220020002000000000000000000000
theorem epk_12 : ep_12 = edgePack 0xaa00aa00aa00aa g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcc00cc00cc00cc
def s_13 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_13 : Nat := 0x44004c004c00cc
def ep_13 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000044004000400000
theorem epk_13 : ep_13 = edgePack 0xcc00cc00cc00cc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xaaaa0000aaaa
def s_14 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_14 : Nat := 0x222a00002aaa
def ep_14 : Nat := 0x88000000000000000000000000800000080000000080000080000002220000020000000000000000000
theorem epk_14 : ep_14 = edgePack 0xaaaa0000aaaa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccc0000cccc
def s_15 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_15 : Nat := 0x444c00004ccc
def ep_15 : Nat := 0x88000000000000000000000000800000080000000080000080000000000000000000000444000004000
theorem epk_15 : ep_15 = edgePack 0xcccc0000cccc g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff000000
def s_16 : List Nat := [0x5500000055000000, 0x3300000033000000, 0xf0000000f000000, 0xff000000]
def g_16 : Nat := 0x170000001f000000
def ep_16 : Nat := 0x800000000000000000000000000000000000000060000000e00000012000000100000001400000010000000
theorem epk_16 : ep_16 = edgePack 0xff000000ff000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaaaaaaaa
def s_17 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_17 : Nat := 0xa2a2aaa
def ep_17 : Nat := 0x20800000000000200080000000000a08080000000000002020000000000000000000
theorem epk_17 : ep_17 = edgePack 0xaaaaaaaa g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xaaaaaaaa00000000
def s_18 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_18 : Nat := 0x222222a00000000
def ep_18 : Nat := 0x2008000000000020000800000000020000080000000002222220000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0xaaaaaaaa00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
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

def m_19 : Nat := 0xcccccccc
def s_19 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_19 : Nat := 0xc4c4ccc
def ep_19 : Nat := 0x40800000000000400080000000000c08080000000000000000000000000000404000
theorem epk_19 : ep_19 = edgePack 0xcccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcccccccc00000000
def s_20 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_20 : Nat := 0x444444c00000000
def ep_20 : Nat := 0x4008000000000040000800000000040000080000000000000000000000000444444000000000
theorem epk_20 : ep_20 = edgePack 0xcccccccc00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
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

def m_21 : Nat := 0xf0f0f0f0
def s_21 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_21 : Nat := 0x107070f0
def ep_21 : Nat := 0x60800000000000600080000000000000000000000000102020000000000010404000
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_6
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_21_1 (Nat.sub p 32)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 43 bds_21 (dagTraceF m_21 s_21 6 f_21) (cur_21 0) s_21 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 43 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := nj_21_1
theorem lb_21 : LowerBin m_21 s_21 g_21 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f000000000
def s_22 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_22 : Nat := 0x1070707000000000
def ep_22 : Nat := 0x6000000000000060000000000000000000000000000010202020000000001040404000000000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f000000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00
def s_23 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_23 : Nat := 0x1f007f00
def ep_23 : Nat := 0x60000000000000000000000000000e00080000000000100020000000000010004000
theorem epk_23 : ep_23 = edgePack 0xff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff0000000000
def s_24 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_24 : Nat := 0x1700770000000000
def ep_24 : Nat := 0x6000000000000000000000000000060000000000000012002200000000001400440000000000
theorem epk_24 : ep_24 = edgePack 0xff00ff0000000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff0000
def s_25 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_25 : Nat := 0x1f7f0000
def ep_25 : Nat := 0x600000000000000e08000000000000102000000000000010400000
theorem epk_25 : ep_25 = edgePack 0xffff0000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_25 : ∀ b ∈ bds_25, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff000000000000
def s_26 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_26 : Nat := 0x1777000000000000
def ep_26 : Nat := 0x60000000000000060000000000000012220000000000001444000000000000
theorem epk_26 : ep_26 = edgePack 0xffff000000000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_26 : ∀ b ∈ bds_26, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xaaaaaaaaaaaaaaaa
def s_27 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_27 : Nat := 0x222222a0a2a2aaa
def ep_27 : Nat := 0x808088000002008000020800020000800200080020000080a08080002222220002020000000000000000000
theorem epk_27 : ep_27 = edgePack 0xaaaaaaaaaaaaaaaa g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0), (m_17, s_17, 5, g_17), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_10
  · exact lb_12
  · exact lb_14
  · exact lb_9
  · exact lb_0
  · exact lb_17
  · exact lb_1
  · exact lb_2
theorem sub_27 : ∀ b ∈ bds_27, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c40c6202300318008b41c5a022c0306206f67b3e79529aa6065241a900540109c084bc4a5a090b44850142802120509008401420020a0ce5404b4f1e0f0573401540001 0x124901d25000a8d00092401a05002a5c022d2808b460789681c25602293808a4206c8f81a2320125781915a060558049520065380894a022518019420024f80093a00a4d80093201a4b80692d0021680685601a138008420020b400825002074008190020540081101717c08c5b02315c05c5300ad7c05b5b00ad5c05b5300ad3c08b4b022d2802b47022d1808b4301697c04a5e01a96c06a5a01a95c2525601694c04a5201a93c01a4e01a92c06a4a01a91c08a4601a90c01a420028fc00a3e0028f40595f09056c2115701654c0894f02252c0894702250c2013f00a4ec0293707c4cc0692f00e4b40692b05c4a40692700e4940692301a4840085f00216c0085a00215c0685600214c0084f01a1380084b00211c008430021080083b0020e8008390020dc028360020cc0083100209c028260020940081f00206c0081700204c08b4a00ad1805a5e01694808a4a02291802a3a00a8d80495e016568059560125480194e022528089460065080293e0024e8009360024c80292e00a4b40085a0161580082d0020940081d0020640081500204405c5f01716c05c5701714c02b5f00ad7802b5b016d6802b5700ad5802b53012d4802b4f006d3802b4b022d2802b4700ad1802b43006d0802a5f00a96c02a5700a94c02a4f00a92c08a4a00a91c02a4600a90c00a3f0028f800a3d01657c0595b01655c0595302253c0894b02251c0894300a4fc0393d00a4ec0293900a4dc0293500a4cc1513100a4bc0292b00a49c0292300217c0085b002168008570161580085300213c0084b00211c008430020fc0283e0020f40082f00a0b80082b0020a4008230020880082100207c0081b00205c0081302c530029440204f0059380164d0069300288f002a340024900095c00e9b0122600445b00296800a590069600244f00293401893002a4401a4b000928002490009200020600681400ed100524c00a9100292c0024a0009240024800081801a050039240020a006c5e01b17408b5d006d6408b55006d4402a5d02096402a550349440395d002564009550025440794901e5040893a01e4d80085d0021680085900216003856002154008510021340084a01a1180084501a1100683e0020c80081a00e05804a340285400295c00a8d00093401a0500b35a024d5808b4e022d0804a5e0209680725601294801a4e02292808a4600690806a3e01a8f40894a022518061390144c40092d0024a4029250024840085a01a1580684e0021080083d0020d40082d0020a40082500208407c5f02316c08c5701f14c07b5f04cd6c1035701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f02292c08a4a00e91c08a4602290c03a3f03c8ec03a370388cc0695f0125780695b01a56806957030558069530125480694f0065380694b01a52806947022518069430065080693f0104f80693b00a4e80693700a4d80693301a4c80092f0024b80092d00217c0085b0021680085701a1580085300213c0684e00212c0084700210c008420020fc0083b0020dc008330020ac0082a0020a40082700e098008230020840081700e0580081501ed7807b52022d2808b4602292803a4600e8f403a350125780795a01e558049520065380894a0225180194200e4f80393d00a4b80092a00249800922002168068560020f400835002074008190020540081101f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c01a4e00e92c08a4a00e91c03a4600e90c01a4200e8fc03a3e00e8ec02a3a00e8dc02a3600e8cc0223200e57c0395b00e55c0395300e53c0394b0225280394700e5180394300e4fc0393b00e4dc039330024bc0092e0024b40085f00216c0085a00215c0685600214c0084f00212c0084700210c0083f0020ec008370020cc0082f00e0b80082d00207c0381e00206c0081900204c008120020465034f928d2e413478ecd0e3824f8dc92e2424786890e1623f7e48edf62377c08cded14f79852dc61476f050db813f6304ed831375cc4cd6912f5784ad5c1273a848ce904f00212cd704a32c11ca404600210c6a03f0020ec270370020cc1602f0020ac1402700208c0301f00206c0101700204c0001f 17 131071 7 127 11 2047 22 4194303
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe101bc0f740df9ebe037c02e035b81b701621ac405801af034c269015200a303440688050819c0b3606484a3cb450446887430d03190222202440009 0x2a5c7c4a01a54034944325e804a42292845233723a6446c12579f8ad3d156092a40653804a50094601284f04f8149d02936542641a4b834968085a0d0ac0613804210082d0104a02074040c80815010221a8d015ae3a350724b80e960352a03a500d2480e971b9283615c052b01a55014a82d1205a2400ad7035ac02b54686a00a97199280395c642a0c048178a62d1405e248b051160922d234092b8ac55004a20181401680c08d170ae069580d2a8a85400ca629144010301a050362f84c5e0d8b795168362b86c560d8a61314845af81b5b116ae06d4c05a780b4e0169b8c97f112dde257b24a61a93c152686a4b0d4921a91c152286a43a0482068fc451d88a37034673857e68adc9157882a61a53c1ca68694b0d2921a51c1ca28694376282064fc449d8893703266e04bda895b1127502460217c042d8085a010ae1a15804298084f0309c02134041f8183e01076020e404198083201062020bc041580827010460207c040d80817010260a4d0040c06c5e0b8ba22d740dac88b55036a20a974052c80a55014a2169242d2088a3a0b46c0e574c8ac839554c2a202174042d00859010b00a158042a808510109a021282c23008450d0881a0f804190082a0504c788e01d1a0693c322701e4d0349800a343a2700e4d0052602b6c466c0889b01d3403a640d4c0704a01c9206a3c01470028d005181b13807268020a0341202a44344700e8d01c9e0093801268024c0040c06814 15 32767 7 127 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc66c22bc3bc0b82a0c9e19e09e098398098092390155e5214283a43a03a03a02e62a224324020208c061060060003000 0x6c6c058d00b1930a306016cbe2c002d00041800b40054795c8c0152656240056b954d42e92e04a580d4a8129400d265c244b6251684900414068240d0895cd10351a561340d4a00e57298a80693cb06bd54d4845a508b46094bd5096a912b04a520349c02928052300a420d47c1a8f5d09eb31350725b444a41c92aa121010b41a1580c27008420107a020d40416808290104a02084041803c5c9e8b01b1501e280394c8628002160342a0795c0d2b01a551f8a806c6c078d00f19262304b26c944c002d00041800b4007279084c01ca641140074b90094240ae049580d2a8125400ca6471448c279144d0040c068140d08908912091a06924 12 4095 5 31 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc019803300581cb0016002a045400a80140227c0cc079605280a5004902910320063c0c10d339e6600bc217802b081a783008208000800000000000 0x8125a7f25601a4e01a427923e712320495e7e15a7d156049520094e0094a01946009427c13e0293a029366d1320192e0192d0085a068560082d008250081d00819008150081101a4c03a487a24401a40791480394400828068247734802b440194c02948761440194000818068147013001b4c7434802b4401b406f1200683c0083003a340193402a34019247023802a34008400094c0684c7234802b447124803a446f2340195c6e1540194c6d1486c144019400681c0081001c5f01c5b01c5701c5301b5f04b5e01b5b01b5a01b57a135601b5301b5200b4f00b4e00b4d9f25f9e25b9a2579525301a4f01a4b01a4701a4301a3f01a3d01a3b8e23901a3702a3501a3301a318c15f8b15b87157821530194f0194b01947019430193f0193d0193b7b139019370393501933019317812f7512b731276b1230085f0085b0085a0085706856008530084b0084a00849008470184600843008410083701836008350082f0682e0082b0082700823008220081f0681e0081b00817008130081201a4c6912803924008280194c6713c029340081808c5d08c5506b5606b5501b4e00b4a00b4600b4202a3d6823902a35542310393d66139039353f1310085d0085a0685600855068540184e008420183e0083d00839008350083200831008300083002c5c6445806c5402c5002a4c58240008580685405a5c06a5805a5454250 15 32767 7 127 11 2047 20 1048575
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe8be0be0ba2a6aa60a22a20a208ea8c18c08a18a08a08a053c5014463483403403021ca1c018218018004a021020001 0x128d200ba200e4c914900b91007200342c00841268e00b1a4eb6c01ed005d9007b04923802c69385b26cb00346c008c001d10022400e5c994a80393013244c24401c812e4a258920042806848038d24ca84a35a926ac03d3807a10265e914b52095813290064e00c9403918032100e3e01c7aee4e5c89881d2d8f25207495b4908045a068ac010f4021a8042d008520109402108045803eb803d6235aa00f50008b00d152052401e4401a98fc5201ea200d400683801042009c01d348a6d803da00fb200f60894d910981fc9c01d34068d80118003a20044801ab90c55006a6025488528803502109e41934008300d050069240250 12 4095 5 31 10 1023 19 524287
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe083800c083000b91ed44b20eb84ab0ea42a902944a112840a0067c19e067418856200860a14184061007f155a92da4ac229081e20604006 0xc5e00c5d06b5908b5107b4d08b450395d0695a06956039550794a079460793e089320792eb71220385e0385d0384e0084a00846048420183e0883a0883601832bf02e0282a02826b30220681e0681d00c5e00c5d08b5e08b5207b4d08b450695a069560794a079460193e0393d03935019320792eb61220885e0685a06856088520484e0784a07846048420383603835bd02e0282a02826aa0220181e0181d05a340793405924bb05ca80540183ca70340392406854b00440382403924af044018240292406854ae0440281402924ad0440181400b4804b400484c008440183cb4034059240485c0382c0281c0381403814028140281400b4900b41b124da82450494e079420593eb0132af12a059260484e058420783eae032ad02a078260381d0281a0281603815058140484cab04400a4400b4006b58a935004b4ca8344a724400c5e00c5d05b4dba34505a5eb925204a4e04a42b823a05a360795eb71520494e04942b613a079360392d0292a029260392505924b505e0685a06856b30520484e0584d0484c0584a05846b2045ac044048420183eaa03aa6036018320382e0382d0281e0281d00b4f00b4e00b4d08a4f06a4b06a4708a4304a3fca23d08a3bc9237c423504a330594f0694b05947c21430493f0593b05937049330592fc012b05927089230784f0684b06847be0430483f0783b07837048330782fbc02b07827088230781f0581b05817a501304a4400828049440081801c5e01c5d01b5d00b5900b5500b5101b4901b4102a5d9125902a55a32510395d7e15903955a21510085d0085a00859008580685600855008510084d0084a0684600845068440083a018360682e008220681e008120085802b5c01b58a035401b500085806854 14 16383 6 63 11 2047 20 1048575
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc82fb82fb80fb80fa82e923d4a9c127c100afa3af809e239c839b039a819a80988497038f1062d94fa63ca63c013a0439813784202f20001020100000200000 0x3a340193402a3401924db04c0084004b5e04b52de34a05b4604a5e04a52dd24a07a4603a3d02a3a02a3603a3505a340495e0595a05956049520194edc14ada146019420393e0393d0292e0292d05856008550083d008350082d008250081d00819008150081100b4f00b4e00b4d06a4f06a4b06a4706a4304a3f04a3d04a3b04a3708a3504a330594f0594b05947059430493f0493b04937049330592f0592b05927059230684f0684b06847068430483f0483b04837048330782f0782b07827078230581f0581b058170581304b4fe834be734704b4304a4f05a4b05a4704a4305a3fe523b05a37e32330494f0794b07947049430793fe113b07937df1330792f0592b05927d912300847d8046008450083f0083b00837008330082f0082b00827008230081f0081b008170081305b5a05b5605b4e08b4202a5e00a5a00a5600a5201a4e08a4a08a4601a4205a3e06a3d05939d21310392dd612903925ce1210085a058560684e008420083d0083a02836008350082d0082a008290582600825048240082107a5a07a5607a4e08a4207a3ed12320395e0095a00956009520194e0894a0894601942d413e0293a02936ce1320692e0692d0085a068560684e008420082d0082a03826008250081d0081a008190681600815048140081103a34039340681402a34029240681404844009540194ccf1440481400c50059240085802b6cd236003a6cd126005a34d016c0696806964ce1600495ccd154008580681c00818068140081000c5f00c5e00c5d06b5f08b5d06b5b01b5906b5706b5506b5301b5104b4f08b4d08b4b08b4708b4504b4305a5f02a5d06a5b06a5905a5702a5506a53d525104a4f05a4b05a4704a4305a3f08a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0893b07937089330792f0592b05927cc1230085f0485e0085d0084f0484e0084b0084a00849008480084300842008410083f0683e0083b0083a008370683600833008320082f0682e0082b0082a008270582600823008220081f0681e0081b0081a0081706816008130081204b4f08b4e04b4d08a4f01a4b06a4701a4304a3704a3608a350594f0594b05947059430493f0493b04937049330192f0592b05927019230784f0684b06847078430483f0483b04837048330182f0782b07827018230581f0581b058170581301c5d00c5906c5500c5101b5e01b5d00b4e00b4d04a5e04a5d08a4e08a4204a3e04a3d04a3c01a3904a3201a310295d0595902955059510493d0593905935049310592d059250385d0785903855078510483d0783907835048310782d078250593405a5405a340193c049340783407954079340183c0483401b4f00b4b00b4906b4708b4300b4104a4f04a4e04a4d08a3f08a3e01a3b06a3701a3308a320594fc814b05947c71430593f0693b05937089330192f0592d0892b0592705925019230784fc604b07847c50430783f0683b06837088330182f0782d0882b0782707825018230781f0581b05817ba01300c5e00c5d06b5908b5105b4d08b4502a5d06a5a05a5602a5505a4a05a4605a3e08a320295e0295d0294e0094a00946049420193e0893a08936019320592e0692d05829b90210381dc301903815b301100c5e00c5d08b5e08b5205b4d08b4506a5a05a5605a4a05a4601a3e02a3d02a3501a320895e0695a06956089520494e0594a059460494202936029350192e0192d05829b80210381dc101903815aa011 16 65535 7 127 11 2047 20 1048575
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb282b280b084b001b000af81ae03ad02ac02ac00ab81ab80ab01a983a48aa480a401a106a0819e8474d44ecc409c321d3200241c2400191619000b1c0b000016 0x3e8511e6028fe2347c8aa3f4531e4028fa1347d0923ec8d003298f91440151a0024d005468009247989a3cc491e84680194c790a23fcd10034b8fc25402cb63e0591ee298f613c7a896002061e2028ef13c771a2014530342780092c0041401a09001020ec3440049601a0700102005c5faba2dd4915c0b8a602b5f03daf016d6c056ae05b5303da900ad3ea26974e34a015a3d30d1a9468603a5f02d2f01e96c074ae05a5302d2900e93e924974424a01d23d0091a7c48603a3f01d1e80a8ec0547402a370151b00e8d6744680595f024af4e456e6a2b534157970ab01654c092a52814f00ca748852e3429512147808a33c050c032840393f01c9f00e4f40525e0292e0149681617c010b6d905a6602ba94158010a66b04f004258a011c010861f03f0041d80a0dc010660e02f0041580e09c01046ed01f0340e80206c01032eb0170340a80204c0102200c5f0062f003174096be04b5d025ad812d5c116aa04b53025a7812d340969601b49025a3822d140968601b410252f81296c094ae04a530252780a9340949605a490252380a9140948604a4102d1f8168ec0b46e05a33024af81256c092ae04953024a780e5340929607949024a380e514092860494103c9f81e4ec0f26e0793302c978164ac0b24e059230042d802168010b2008570242b00214c010a20084702423002115b00880083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102604c5e00e2e807154038a404b5600daa806d380369a01a4d02d228068f40b47202a3500d188065340f28a0193d03c9c80e4d403262048560042a8021340108a0083d0041c8020d40106201c5e00e2e812d78096ba04b4e00da4812d080368202a5d02d2c80a9540b4a205a3d02d1a80e5740f2b20395503ca881e4f40f26a0085d0042c802154010a204846004228221100107a0083502dad016d580369c02b4d015a2806d08094bc05a5a02d2b0129480548c02a4500d1f0068f40b272de13101c96b984a40724adc12102c2b0021540107a00835004168020a40104a0082100da6806d280368c02b450252f0069680b4ac01a5200d270069340b47c01a3d00c96b904a40724a0192102c2b0021540105a00829004128020840f4b407a5600d2700e9340748a01a4203d1f3748c8092bc0795a03cab0125480728c039457109f00a4e80526cdc13200c970064b40f0ac00855004168020940103a008190040a8020440349a01a4a00d2300e914092bc0195a03cab0065480329c0194d7009f0064e80526c0193203c970064b40f0ac008550040e8020640102a00811 16 65535 7 127 11 2047 21 2097151
def cc_27_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40600b0017829c84e027013809c0481a4011c17663909a0ad006803401808b435a02b09580ac05212901402a004c10680300006 0x20e28800934850a2002490092bd2115a900ab01254a3e28d0b1458f09f4744f63825d1b12d6e02d2a81580d03a008190340a8020462e49002a448b11c3f84c228098008408a09200ed60056a9193480152c00e952304911523400cae42c521f82811305c0042801a0f00106003a50014a801a170010a0a8044025a84389421a2a0a7044004a641c4f21425800a4c850940025320e27800b4c8182a01a130098bd1145a8822b01314a1e6b50c356859a73d4d340349a03a4900d2280e906124730823100ca680a5240328a029418309cc144c5b40b4a60568202701a1340d0980084903422c0810801082008403701e8a40d5fc4880595c7d8aa4004f001030f4014 13 8191 6 63 11 2047 21 2097151
def cc_27_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd62b28cca0308893be2c8890a1c28509a1d5b356425805504510d3831ec07801e007801e006c3112844010043c10c0c24303180c00204002 0x1da23dc930054893f23c00cae41455003258f5128014920064800949c04a420151b00a8d40b294059469589ec584d62e25b2a12502c250161180949c04a428b91d4f08d80524c0292502c250161180b69e05b4b02da3816d0c0549e02a4e0152580a91c0548604a420151f80a8ee7a47402a370151b00a8cc0b29e0594b02ca501651c0b28c059439489fc984ee2a26eff1330149780a4ba7625a0584f004258161280b08e05846004219bc0fc01076300370041980a0bc010560282700411bb807c01036ec01700409816d100b4d93326401d2600a8f00f2980593c0249600e8d00326802a3400c9201a1300108004b5e025a94e0d280b68c04a5e025294dc9280f48c03a3d0151d00a8d80746a05a3402cab4cc5540329d2114a9b0a30065080b27c0793d02c970164b40b0b4058560340e8020640d02a00811015b600ed800f6a003a6c015300169400b4680496c998ac016540072780292c5902a0168d0012b8b105400e280168d00f26805924014a800e4915e08803a50014922b4112668bc05c5d991ae806d66206aa01b5102da6cc4d14094bc02a5d01d2c80a9540f4a403a5101d280129380b49204a4202d20cc08e80b46c0495e01cae80a564072aa05952014a880a5400929c07949024a10165065e2740793601c9680a4a80524c0392502c9201a174010b206855004288161340b0940584666822ab0112564912a2380151a4b4d600769002b449612c00a9200748929234928ac0065423e2892713c7e8a200a8d20e288009340151a42851001249263449292e42c952482992313c00c962ac1100d09800840 14 16383 6 63 11 2047 21 2097151
def cc_27_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4d194216c506b026a0269816882620d60045e045d815b8453904e0b4d814d803e9e3e012f9d2e82298a240b2283218221012100121e110210020f81011d0002 0xb8be05c5b02e2b81714c056be02b5e015ad80ad5c056a605b52015a780ad2ece69402b47015a300ad0c074be05a5b02d2d00e95c0b4ac05a5301d27d9492c0748f632430151f80a8f80747a02a370151a80a8cc054640295f024af00a56c052b40295702cab00a54c052a40294f00ca700a52c0529402947b00a300a50c03284029370149b00a4d40525f5f12e0149681617c010b60585a02c2b816158010a67504f004258d411c010860283f0041d80a0dc010660f02f0041580e09c010460281f0140e80206c01032028170340a80204c0102205b5a015ab00ad340568a04a5e02d2d016958094a402a46015228068f80547402a3600d19016568072ac0394d01ca280a4f8052720293201c98cf44c00725a0192901c928064840b0b405856034168020a40d04a0082102e2f81716c0b8ae05c53015af80ad78056b605b5a015ab80ad58056a604b52015a7806d38056975d34a015a380ad180568601b420152f80a96c0b4b402a570152b00a94c0549e02a4b0152380a90c0547e02a3e0151e80e57c072b60595a01cab80e558072a60394f01ca580e51c072860293f0149f00e4f40525e0292e0149580a4a4052460292201c90ce84800b0be0085b02c2d01615c0b0ac008533982780212c6208e008430141f81a0f401076008390141b80a0d40106600831014178020ac0504e0082301c0f80206c0702e0081301d1a0064d0054680192400ca601a0f00106005b54ad9a400ad100f4a95a24801d220168d0032b90f15400ca6564522b028801940025a200e8d21c288039340252200a8d21a288029245d82200655009288008180340a00adb2ac6c005b4401d365549800f48805a34aa0b64845a2202c953160024ae4c4550032990c1445d02a00b1500549002a449191c00e8d0032b90915401c9e0064e003268f513001d1a012d78096a402b46015a28169780b4a54824aa192300e8f6a04754f23601d1a80e8d2702b53015600ca74b45363228a0194201c9e8064e80326c0393500c9a00a4b80525ade05a5c02b01a0740d02a02a440162f0131480b6b405b56015a752cd340b4bc05a5201d2680a9280548c02a450152251c8ea8446c0595a02cab00a53a9a29a0193e00c9900a4b80525a0585a02c2b00a138050840681d0340a80e8d0032694b34c015223d88e0074680195c840aa0064f1ea2700393400c9800ed500769803b449212600a910032b906154014960064a003248f51200151a0064d00324802a4400c9200a8d00f6bc07b52a41a551cd18094bc04a5201d2300e9168c47a02a3a0151b5148d4054693715a978ab00653a5829b1814500ca100e4f80727a0292d00c950064980524a019246e82d2d81580d03a068150152200649005688019200152200f178098a407b5a03dab00ed3a7e69a07a5e03d2900a9340749403a460152280a912864754223603cad01e5580729d4114d00c9f0064c80725c0392d03c2d01e1580709c038420340e81a0540546801924 16 65535 7 127 11 2047 21 2097151
def cc_27_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd78ad505d481c421c381c380c301c300c281b39ea59c804b80007b897b8077097681768066a066015c1433d13301291429002489248020091f811f800fa0001f 0x3a6cc01305fc5b0032d00296400cb0012572f82a97813c0149a00695009488039240041401a090038a001c5e00e2e806d74036b201b5500da8806d240368202a5dbb92c80a956fa4a207a4dbe12280e5740f2b20395503ca881e5240f2820193d00c9d0064d80726a0685d0042c81a154010a20784d03c2501e1181108a0884400d1a5e4540052b97a35abc1ab006d380368404a5ebb92d5d8958094a401a4e00d250069180348401a3e00d1e8065280328d641397b89880a4b638252029257a890b80168110ac0883d0441a81a0b401052068250041081e968074ac01a4e00d2680e9140348403a3e9f9190125780f2b407956024a90065180728b1e13e0149d00a4d9ea2640192e00c9681e1680f0ac0882d01c1281a07401032068150040880717c038b601c5700e2981ed7f046b77e35703da9806d3c0369601b4700da180e97c0f4b603a5703d2980693c0349a01a4b00d2500691c0348c03a4501d1fd8c8ec0746f3e23300caf812578032b60195a00cabdec558032a60195200ca78065380329a0193fba89f0064ec03274019370149b0064cc032640192fba0970064b40f0be0085b6f82d02215c110ac0085300c2780212c0308e008430441f8020ec1106e00833044178020ac0704e0082300c0f806074010360081900c0b81a054010260081100dae5b8d529669801a3c7a91c0068d0074617212801c9200b150036b96d35401d1e0068e23c46801a30b809400e4900149804c5e03e2d01f158098a407b5a03dab00ed380769a07a5a03d2b006935ea49201a458f120db88e6da4620294d00ca480a514032820393d01c9a80e4a4072420785a03c2b01a1340109206845004208020e4010620394403dad01ed58074b407a5600d2700690a7e47c03a3d024af0125480728c039450149d00a4d80724d6b12503c2d01e1580705a0682502e2f81f16c0f8ae05c53015af816d6c0f6b402b5703dab016d4c0569f7134b015a3dbcd0c074be04a5e01d2d80e968074ae07a5601d2980e9480749e01a4e01d2580e9280748f6c24601d218069080747f5f23e01d1e80e57c072bc0395b01cab80e54c0b2a40394f01ca5da85280728e0394601ca180a4ec05274039390149b80a4d807266039310149380a4980524a0585f0042d81e1680f0ae07856004299e013c0109638047004218800fc01076028370041980e0bc0705a0082b0041480e09c0d04a008230041080e07c01036038170040980a910096bc04b52015a300ad140b4b405a5601d1e80e8d4052b40595600ca700650ad026c02935a589700a4b40b0b4058560140e81a054034b9622549f91e598530052880192c7a8940064900524003b5400d2e584952c829802944014960064a23824801920004a60131780b8b405c5602629016d680b6ac02b4e015a680a9340349202a4500d2080a8f40546a0595a02cab006535ea292019458e0a0d884e6c22620292e014910161680b0ac0684d0042481a11401082008390041880ad780b6a54b34a015a300e9780b4a53f24a01d2300e8f40547402a360151a80a8d0092bc0595a02cab0125480329cf514a8f8a30065080527c0393d0149700a4b40b0b4058560340e8020640d02a00811 16 65535 7 127 11 2047 21 2097151
def cc_27_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa1aa706a681a680a601a581a501a500a481969c9582948291078e068e008d818d018a856251551a540253814e0b4e004e00468f31aa06570306030000850001 0x3428bc07c5d01dae806d64076aa01b5103da6e80d14054bb972590152ae7c944072ba0195901caa8065440f2920794101c9e80e4d40d0ba008590342a8021440f09407846a312000e8f003461941488e8a000a4d0094699b1500051a002100052b99c35acd1ab664d2b3068c04a5ecb92d658958094a401a4e01d2500e91803484f523e8e91ed984e6482620292d00c9480a49403242e205a5e82b0020e4010620682d0041481a09401043901340040c00a8d0012499424c0152258855326278f512c0040c0220500749801a40a2918478530052718f130c809e0024923a4998f244830aa6384f00525807c5f00e2dedd15c038a607b5fdb1adec8d5c0f6a601b4fd89a5ec0d1c0368603a5f03d2debc968074afa925603d2980693c0349c03a4d01d2380e9140348601a4201d1fda88faca47603a37a4919d108c80f2be0495ed38ade9056b442af9e15603ca98125480728e0394601ca2e744ff2a27d9213b0149d6444dc0526d8d1338d0990064bc0325c0192d03c2f80216dc20b4088575e02b00214c0309e0084b0442380210c1107e0083b0441b8020cc1105e0882d0041580e09c1104a008230440f81a07401036008190440b81a054010260081103daf01ed4b14695873460252f01e9680f4ac04a5200d273d492a3e48c01a4201d1f00e8f40727a0393500c9680a4a40324a0292103c2d01e1580d05a008290341280208401468039340042000ad73146a002a5c01d2c00a951ea4a143130c489400e490110b80085001e2e00b160058a91f4500152661c900034600395cc30a80064c2842400885c004280221300108006b4f035a581ad280d68e07b46035a181e93c0349607a4700d2181a8fc0147606a3700d1981e53c0f2960794703ca181a4fc0d27606937034998064bc112560892700c9180e13c070960384701c218060fc010760383701c198060bc070560382700c1180e07c070360381701c0980f17c078bc03c5b03e2d00f15c078ac03c530262901ed7c036b607b5a03dab81ed58036a603b4f01da75d0d340f4be07a5b03d2b81e94c0749e02a4d01d2580e9240748e02a4501d21e2c9040347f8823bc291b8068cc072be0395b03cad00e55c072ac0395300ca78065380329a0193f00c9f00e4ec072720193300c9900e4c40725e0392e01c9580e49c072474012203c2f80216c0f0b40785703c2b00214c0709e0384e03426e10130010960084901c2380e1140108603842004208021000307e0083b0441b8020cc1105e0082b0441380208c0703e0881d0040d80e05c0702a00813bd0a600a512ee2780193802c9a0064c3024880495cbc89e00a4d0052480295c 16 65535 7 127 11 2047 21 2097151
def cc_27_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf42edf2ab2d99fa689ac73ac4b51460a418940033f813f013a893609308b24192283228022801d8a1d80131512810f860f800f01061205810207018101010002 0x969e04b4b025a3812d0c0549e02a4b0152380a90c0547e02a3b0151b80a8cc0729e0494b024a500e51c0928c0494301c9f81e4ec0726e079330149780a4b805256029270149180a4880909e0084b0242501211c0908c008434181f8020ec8a06e00833014178020ac0504e0082303c0f80206c0702e00813025a7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0728e0494301c9f81e4ec0726e0793301c978164ac0724e0592301c2780212c01094048470042301210c0d07e0683b0341b81a0cc0b05e0582b02c1381608c0d03e0081b01c0b81a04c098be04c5b0262b81314c096be04b5b025ab812d4c0b69e05b4b02da3816d0c074be03a5d0252d812968074ae04a5601d2a80e93c0f49603a4703d2180e8fc0b47c05a3b01d1b8168cc0b4640395f01caf00e5740929e0194e024a6f14530092960494a024a3f105180928bc0144024a18065080927e0593e0249eefc4f0092760293a0249b80a4d80926bbe134024998124c80925e0792e0249681217c010b60485a0242b812158010a68204f0042591011c010860583f0041d8160dc010660782f0041580e09c010460481f0240e80206c09034008190040c01205c0902c06815de80a00204c0102207b5e03dad01ed580f6a401b4e00da5006d180368404a5e03d2d01e958094a401a4e00d250069180348401a3e00d1e8065280328c0393d01c9c80e4d4072620392d0149480e494052420785a03c2b0220f401072088350041881a0b4010520682500410806d3c0369601b4700da181e93c0f49607a4703d218068fc0347601a3700d1980e53c072960394701ca18064fc032760193a00c9b8064d8032660392f01c9580e49c072460784f0042581e1280f08e07846004218060fc0107601837004198220bc01056088270041180e07c01036038170040980ad3c0569602b47015a180693c0349601a4a00d238169180348601a3f00d1d8068dc034660394f01ca580e51c072860293f0149d80a4dc052660192f00c9580649c032460584f004258161280b08e058460042180a0fc0107602837004198060bc01056018270041180e07c01036038170040980717c038b601c5a00e2b81f158038a601b5f025af006d6c036b401b5703dab006d4c036a401b4f00da7006d340f4be07a5b03d2b81e94c0349e01a4b00d2380690c0347e01a3d00d1d8068eb76473ba23800d1b8068d80546bb923400d198068c4072be0395b01cab80e54c032960194a01ca480651c0328c0194300ca08064dc0326c0393501c9780e4ac0724e0392303c2f80216c0f0b40785703c2b00214c0309e0084b00c2380210c0307e0183d0041d8020e40306e06835004198020c41105e0082b0441380208c0703e0081b01c0b80204c074d9a826001cb601e5a0072c804960024ae680550072880885403d2600e8f26e4619c14c014a265c4f00b270059349089866c8f00546801924014ae00a4d0074d9b526003d1e6d05b0052d002964d98b06684f00526948240c711c00e8d3322980294401c9e00a4e005268f513001d2e64c9428e4600395c014ac00a551ea2a19813c0149a022170010a004a5e03d2ee8c954094a403a4601d2280a8e80546c0395601caa8065380f29a0794500ca101e4fa6e2640492d00c950064980924a0192403c2d01e1580d03a068150149c00a4d00b249ad23dd611a812538092840393601c9a80a4a80b24c0784a03c2300f1780f8ba01b5900da880e978074b203a52d7128eac940072bdaa15d024a70125080726c039350149500a4980d0ba0385503c2501e1180124807a6cd093200e9500f2a9a813c024960024900749a03a4503cab6845540f28c07945d309f00a4e80526d2113203c976944b40f0b4078560340e8020640d02a0081101d220069a0074c9a3258024b66845600f2a003944004ae0031400349803924 16 65535 7 127 11 2047 21 2097151
def cc_27_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb180ae86ad82ad80ad01ad00ac81a907a802a80090308e838e018d818d808d0188898880860585818501850084817f8a5653412a2d282d002d002c02152e002a 0x7708c00529003944d609c77813001081db244ec81276c8d3b2469dc3440252e7689539225003924004147600903a25003924025a781ed2c0f68e04b430252781e92c0f48e04a43f011ff7c8efba46fd723301ca780e538072960394701ca18125080727e0393bd589d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c0909e0084b03c2501e11c0f08c008434401f8020ec9406e00833eb0178020afaa04e0082301c0f80206c0702e0081300d1a7404e00726802a4c01c92740940056d9d3360e913600e9a0074c9d126002c9c73c4a007249cd3440252e00e8d3922500392401526007143924a002b6ce61b072c9b0034d003a6400d30012973944a9c812801c9200f17c078bc07c5d01daff90d74076b601b5901dab80ed54076a601b51025a781ed2c0f68e04b4301d2f80e978054bbe325c01d2d80e964074ae02a5501d2980e94bc24a3d42500252781692c0b48e04a4302d1ff388ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393bd489d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c070be0685d0042d802164070ae03855004298021440909e0084b03c2501e11c0f08c008434381f8020ec9206e00833108178020ac0b04e0082301c0f80206c0702e0081300da7806d2c0368e01b430252781292c0948e04a4300d1f8068ec0346e01a3301ca781252c0728e0494300c9f8064ec0326e0193301c978164ac0724e059230242780212c09094048470242300210c0307e0083b00c1b8020cc0b05e0082b02c1380208c0f03e0081b01c0b80204c078bc01c5a00e2b00f148096bc04b5a025ab012d480969c04b4d015268169240548a05a4102d1e8168e40b46a05a31024ad0125580329a0794900ca281e5040727a0793901c9a81e4c40b25c059220242d0121580d09a00849034228021050c07a008392381a8020c407299c214001da7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0793b01c9b81e4cc0725e0592e02c9580e49c0b246059220242780212c09094048470242300210f8607e0083be081b8020cc0b05e0082b02c1380208c0f03e0081b01c0b80204c0969e04b4b025a3812d0c0949e04a4b0252380e90c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0793b01c9b81e4cc0725e0592b01c9381648c0909e0084b0242501211c0908c008434201f8020ec8c06e0083302c178020ac0b04e0082303c0f80206c0702e00813 16 65535 7 127 11 2047 21 2097151
def cc_27_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc64e6261b13018901c342d7946a2353c2a886bc3815fb42ef9c7780b80797596ab9e4b551b944db026d8034849a204d10065861f278f80062341c2a0d0200abc02060002 0x1ec25a73c9598e24a6249197223e48c8c80495e7ac569ff1560125480194e00a528029460065080193e00a4e8029360064c8f512e46c4b4e605a304158008290020840681d0020640681500204402b48006d011c23c53c5000392c7ec481fc12c46c8e1fb2344245519914c00e4f005c5f00716e1545700714c02b5f016d6e1435a00ad5e0e356016d4c01b4f006d3802b4d00ad1c02b45006d0c01b4201697c04a5e83096e0925a81c95e0325601694c04a5200a91c02a4600a91401a3f0068f801a3d01657dea15b73855c0595300653db114b62051c019435c44fc0293b59c4e4029375444cd4e1318084bc0392d8004adfe1297f449c039257e848d1a12101617c0085b394168088573001580085300613c0084b02211c008430220fc0883d0020ec028370220d4008330220bc0682d0020ac0082902209c0682500208c0082102207c0081b02205c0081301697805a5264c9298624600a8e802a360125780595a01655804952006538f514a47c5180194200a4f80193a0064d80293200a4b80292d0161680585601a0740081901a05400811016d3c05b4b016d2805b47016d1805b4301693c01a4b01691c01a4301a8fc00a3b01a8dc01a3300a53c0294b00a51c029430064fc0093b00a4dc029330064bc0292b00a49c0192301613c0584b01611c0584301a0fc0683b01a0dc068330060bc0882b02209c0182300a07c0281b00a05c0281300b17c02c5e00b16c05c5a00b15c02c5600b14c04c52016d7c01b5b016d6805b57016d5801b5300ad3c02b4e7ccd3402a5f00a96c05a5a00a95c02a5600a94c01a4f00693801a4d0068fc01a3e00a8ec02a390068cc01a3200a8c40595f01656c0595701654c0294f00e5340294b00a5240294700a514029437e05040193f6c04ed851370064cc0292f00a4ac0292900a49c029235304840585f00216c0585a01615c0585600214c0284f00a1380684d7dc1300084b0021240284700a1140084300a108008410021000183f0020ec088370020cc0282f0220b40082b00a09c0282500208c0881f00206c0881700204c01954012510029340020600681400717801c5d006d7401b59006d5401b51006d2401b4100a97405a5900a95405a5101692405a410068f401a3a0068d802a3500e575e815900e555f5151016535ca14501a1740085901a154008510161340584a0161180884502211005b5a00ad5801b4e006d3402b45006d0804a5e01696805a5601294801a4600a91401a3e0068f40293952c4c40392d4704a4039253d44840585a0161580883d00a0d40682d0020a40682500208402a5c006d2801b467a4969c825600693801a425c08f8f6232012579e815a7c8558049520065380194a006518019424784f80293a00a4d8f51320064b80192d390168088560220b40882501a0740081901a0540081100717c01c5b00715c01c5300ad7c05b5b00ad5c05b53006d3c01b4d006d2c01b4a006d1c01b4600ad1401a5f01297801a5b00696801a577d095801a5300694801a4f00693801a4d0068fdf323e0068f40595f79c56dc715701654c0194f00652c0194700650d6f13f00a4ec029375284cc0192f0064b40192b7c44a40192700e494019230064840585f00216ce305a02215c0885600214c0184f00212c0184700210c0883f0020ec028370020cc0182f0060b40082b0020a40182701a094008230020840881f00206c0881700204c01c5d01316401c5501314403b5e00ed7404b4e012d0802a5d01696402a5501694405a3d0168d40395d006564039550065440494a00e5180393d00e4d40392e0164880685d002164068550021440484a01211804b4f002d2c00b4a012d1c00b46012d0c04a4f01292c04a4701290c06a3f01a8ec06a3701a8cc0494f01252c0494701250c0593f0164ec059370164cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec038370020cc0382f00e0ac0382700e08c0381f00e06c0381700e04c03c5f01317803c5d012d7c04b5b012d5c04b5300ed3c03b4d00ed2c01b4900ed1def34500ed0c01b4101297c04a5b01295c04a5300e93c02a4d00e92c05a4900e91c02a4500e90c03a410168fc05a3b0168dc05a3300e56c0495a00e5640395700e5580395300e5440394700e5180394500e4fc0393b00e4dc0393300e4bc0392e00e4ac0392700e48c0592201217c0085b012168048570121580085300e13c0384d00212c0384a0021240084800e11c0384601a115ee04400210c008412300fc0083b1380dc008330160bc0082b01609c0082300e07c0081b00e05c0081301249005a487b08e003a3400a5213814001e4f1eb13801e4d121130006491e923800e8d00193c7a04e0079340064c004c5f01f16c07c5701314c04b5f016d6c05b57012d4c05b4f7a8d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c07a4b6bc92803a4701e91807a4300e8fc05a3b0168e803a370168d807a3300e55c0395600e5540794f0065380794b6905280794701e518079430065080793f01e4f80593b00a4e80593700a4d8079334d44c80492f0124b80492d01217c0085b01e1680785701e1580085322c13c0084b13411c008430900fc0083b0160dc0083301e0bc0082b00e09c0082301e07c0681d00206c0081901e05c0681500204c0081100717807c5a01f15801c5201ed6807b5600ed1803b4500a935e524900a915d124100e5340194900e5140194100e4f40393501e1680785601a1340084901a114008410020e40083100ad3c02b4b00ad1c02b4301293c05a4b01691c04a4300a8fc02a3b00a8dc02a3300e53c0394b00e51c0394300a4fc0293b00a4dc0293300e4bc0392b00e49c0392301213c0084b016128058470161180084300a0fc0083b00a0dc008332240bc0082b12c09c0082300e07c0081b00e05c0081300e901cd23001a13000840012d7805b5a016d5804b52016d39d334a016d19cc34200a97805a5a01695802a52006939d124a78891801a4200e8f803a3d00e578049526b85280394600e4f40293a00e4e40593800a4d80393500e4d00393100e4b40292a00a4a40392600e4940392400a4840585a0161582303d0020e4058350020c40682d0020a406825002085ad1480164e0039347404a003924 17 131071 7 127 11 2047 22 4194303
def cc_27_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fd742aa9e75cdeaa592ca7c991258732c256891628723239001bc18de006f00328a140a89e04490c2401120006c48350217070b40858042a04081a024380e08010c0001 0x2b4f012d2c04b47012d0c02a4f01292c04a4a00a91c04a4601290c02a3f0168ec02a370168cc0494f01252c0494701250c0793f01e4ec0793701e4cc0592f00a4ac0592900a49c0592301e4840484f00212c0484a01211c0484600210e2103f0020ee1f0370020cc0582f0020ac0282700208c0781f00206c0781700204c04b4f012d2c04b47012d0c02a4f01292c02a4701290c02a3f0168ec02a370168cc0494f01252c0494700a50c0793f01e4ec0793701e4cc0592f00a4ac0292701648c0484f00212c0484a01211c0484600210c9703f0020ec5b0370020cc0582f0020ac0282700208c0781f00206c0781700204c04b4f012d2c04b47012d0c02a4f01292c04a4a00a91c04a4601290c02a3f0168ec02a370168cc0294f00e52c0394700e50c0393f00e4ec0393700e4cc0392f00a4ac0392900a49c0392300e4840484f00212c0484a01211c0484600210c9603f0020ec5a0370020cc0582f0020ac0282700208c0381f00206c0381700204c04b4f012d2c04b47012d0c02a4f01292c02a4701290c02a3f0168ec02a370168cc0294f00252c0094a01251c0094601250c0693f01a4ec0693701a4cc0592f0024ac0292701648c0484f01212c0484701210c0783f01e0ec0783701e0cc0582f00a0ac0282701608c0681f01a06c0681701a04c04c5f01316c04c5701314c02b5f00ad7404b5b012d6802b57012d5802b5500ad3c05b4b00ad1c05b4300a97c02a5e00a97404a4f00693804a4d88c93004a4b01292804a4788891804a4587891004a4300690804a3f0168f804a3d01257c0495b01255c0495301e53c0794b01e51c079430164fc0293b0164e4029370164cc079310124bc0392d0124ac0492a01e4a61d12801249c0492600e4961c12401248c0492101217c0085b012168048570121580085325413c0084b16411c008430160fc0083b00a0dc008330120bc0482d0020ac0482a0020a40082801209c0482601a0961b02400208c0082101e07c0081b01e05c00813006d2801b4601697805a5a01695805a5200693801a4a00691801a4200a8f802a3a00a8d802a320125780595a016558049520065380194a0065180194200a4f80293a00a4d8029320064b80192d016168058560220b4008290220940082101a0740081901a05400811006d3c01b4b006d1c01b4300a93c02a4b00a91c02a430068fc01a3b0068e801a370068d801a3301653c0594b01651c059430064fc0193b0064dc0193300a4bc0292b00a49c0292301613c0084b01612805847016118008430060fc0083b0060dc0083300a0bc0082b00a09c0082302207c0081b02205c00813006d3c01b4b006d2801b47016d1801b4300e93c03a4b00e91c03a430068fc01a3b0068dc01a3300a53c0294b00a51c029430064fc0193b0064dc0193300a4bc0292b00a49c0292301613c0084b01612805847016118008430060fc0083b0060dc0083300e0bc0082b00e09c0082300a07c0081b00a05c0081300717c01c5b00716801c5701715801c53006d7c04b5e006d6c01b5a006d5c05b56006d4c01b52006d3c01b4e006d3402a5f00a96c02a5700a94c01a4b00692802a4900691c01a4600690c01a410068dc01a3600a8d40595f01656c0595701654c0194f00652c0194700650c0193f0064f40193b0064ea191398604e0019370064d80393585c4d0019330064c40292f00a4ac0292700a48c0585f00216c0585a01615c0585600214c0184f00212c0184700210c0183f0060f40083b0020e40183701a0d4008330020c40282f0020ac0282700208c0881f00206c0881700204c02b6c834d8002a6c0169a002a6401298004a5c81495002a4402215004b5e016d7608355012d4802b4600ad1402a5600a95401a4e01693405a4500690804a3d0068e801a360128d401a3400e4f4039350164a5381210161680585601a0b40582500e8f003a3401e4d004a4e01290802a3600a8d61113d8404d40392d01e4940584a01611802c5e01717401b59006d4402a5e84c97404a4e01290802a3600a8d40295e00a564029528485460f15000e4b40392501a17402855016128058460028d005b6c818d9002b540169520d24c0128f000a3400ad3402b4501695a0625501691805a450168fa0b23d00e4b60a12900e495211210161680585601a0b40082901a0940082100ad1001b6800ad92083580129b20625801694002a4400297000c500065300293481917805c5d00ad7401b5900ad5401b51016d360534500a97401a5900a95401a5101692405a4100a8f402a3500e575eb15900e5560415101a1740085901a15400851016128058465b89518a24c3d48f20113800e4d000828022091fc1240020a1502408048f11b23000a5200194000e4d002a5c 17 131071 7 127 11 2047 22 4194303
def cc_27_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf555a2b2a55927578c0f40ca9b5a2b34f59802986922548f043bd79d80cea04750039031c408e200708138401c004d90e6b8235c014ec054a6152a00940040002000002 0x1b4f006d2c01b47006d0c04a4f01292c04a4701290c01a3f0068ec01a370068cc0494f01252c0494701250c0193f0064ec019370064cc0592f0164ac0592701648c0484f00212c0484a01211c0484600210c0183f0020ec018370020cc0582f0020ac0582700208c0781f00206c0781700204c01b4f006d2c01b4a006d1c04b46006d0c03a4f00e92c03a4700e90c01a3f0068ec01a370068cc0494f01252c0494701250c0193f0064ec019370064cc0392f00e4ac0392700e48c0484f00212c0484a01211c0484600210c0183f0020ec018370020cc0382f0020ac0382700208c0581f00206c0581700204c01b4f006d3401b4b006d1c01b45006d0c04a4f00292c00a4a01291c00a4601290c01a3f0028ec01a370068cc0494f01252c0494701250c0193f0064ec019370064cc0592f0164ac0592701648c0484f01212c0484701210c0183f0060ec018370060cc0682f01a0ac0682701a08c0581f01606c0581701604c01c5f00717401c5b00716801c5701315801c55006d7c04b5e006d7401b4f006d3801b4d01297c04a5b01295c04a5300693c01a4b00691c01a430068fc01a3d0068ec01a3a0168e6402380068dc01a3600a8d63f2340068cc01a3101257c0495b01255c0495300653c0194b00651c019430064fc0193d0064ec0193a01e4e63e1380064dc0193600e4d63d1340064cc019310164bc0592b01649c0592301217c0085b012168048570121580085300613c0084b00611c008430060fc0183d0020ec0183a0020e4008380060dc0183601a0d63c0340020cc008310160bc0082b01609c0082301e07c0081b01e05c0081300717404c5900715404c5100ad7802b5d012d3804b4200a97401a5900a95401a5101292802a4600a8f402a3500e5740795900e5540795101e4f40793500a4a40792101a1740085901a1540085101212804846012d3c00b4b002d2804b47002d1804b4301293c04a4b01291c04a4301a8fc06a3b01a8dc06a3300a53c0294b00a51c0294300a4fc0293b00a4dc0093300a4bc0292b00a49c0292301213c0484b01211c0484301a0fc0683b01a0dc0683301e0bc0782b01e09c0782300a07c0281b00a05c0281300b17c04c5e00b17404b5f012d6c04b57012d4c02b4f00ad3402b4b006d2402b478e8d1402b43006d0402a5b01296802a5900a95c02a5600a94c02a5100a91c02a4600a91402a3f00a8ec02a3700a8cc0495f01256c0495701254c0294f00a5340294b01e5240294700e5140294300a5040793f01e4ec0793701e4cc0292f00a4ac0292900a49c0292301e4840485f00216c0485a01215c0485600214c0284f00a1340084b00a128008490021200284700a118068458e4110008430021049f03f0020ec630370020cc0282f0020ac0282700208c0781f00206c0781700204c04c5f01716c05c5701314c02b5f012d7802b5d00ad5c02b55012d4c04b5200ad3c05b4b850d2802b47016d1805b4300a95c02a5600a95405a4f00693805a4b82492805a4701691805a4300690804a3f0128f804a3d01257c0595b01655c0495301e53db614b01e51d821430164fc0793d00a4ec029370164d4059330164bc0392d0164ac0592901649c0392501648d3512101217c0085b016168058570161580085327813c0084b18811c008430160fc0083b00a0dc008330160bc0682d0020ac0082901609c0582500208c0082104c07c0081b01e05c0081300717805c5a01715801c52016d6805b5600ad1802b4500a93401a4900a91401a4100a8f402a3500e5363614900e515b31410161680585601a1340084901a114008410020e40083100ed3c03b4b00ed1c03b4300e93c03a4b00e91c03a430128fc05a3b0168dc04a3300a53c0294b00a51c0294300a4fc0293b00a4dc0293300a4bc0292b00a49c0292300e13c0084b00e11c008430120fc0083b0160e8058370160d8008332700bc0082b18009c0082300a07c0081b00a05c0081300a5018113001a1300084000ad7804b52848d2802b4601297805a5a01695804a5201e939b524a01e9198024200a8f803a3d01e8f002a3a00a8d802a3500a8d002a3200e5780595a01655803952006539b314a8cc5180194200a4f80393d00a4e80293600a4d40293400a4c80292e00a4b40585a0161581202d0020a4078250020840681d002064068150020461124801e8e002a3466c4f00293400e92002a448408e22d1308bc130008408b05122a0148b04d22a1348b49100495c8ac5517913c00a4d0008188a40500a13c00a4d004b4f016d2c05b47012d0c02a4f00a93802a4b00a91c02a4301290802a3f00a8ee0f23a00a8dc02a3600a8cc0494f01652c0594701250e3113f8c04ee2e1378a04cc0292f01e4b40292b00a49c0292500a48c0484f00212c0584a01611c0584600210c9b03f0020ec5f0370020cc0282f0020ac0282700208e2701f00206e2601700204c02c5f00b17805c5d00ad7e3535d00ad6c01b5900ad5c02b5500ad4c01b51012d3c05b4b016d1c04b4300a97c02a5e00a97402a4f00a93802a4b00a92402a4301290802a4100a8fc02a3b8388e802a3700a8d802a3300a57c0295e00e5763415c00a56c0295900a55c0295500a54c029528c85462515001253c0594b01651c0494301e4fdb213b01e4dd7e13300a4bc0792d00a4ac0292700a4940292300a17c0685d00216c0085900a15c0285500214c0085101213c0084b01612805847016118008432680fc0083b1780dc0083300a0bc0082b00a09c0082304007c0081b01e05c00813006d3c01b4b006d1c01b4300a93c04a4b00a91c04a430068fc01a3b0068dc01a3301253c0494b01251c049430064fc0193b0064dc019330164bc0292b00a49c0592301213c0084b01212804847012118008430060fc0083b0060dc008330160bc0082b00a09c0082301e07c0081b01e05c0081300b17801c5a00715802c52012d7804b5a012d5804b52012d3804b4d01296804a5600693405a4900691405a4100a8f405a3900a8d405a3100e5340794900e5140794101e4f40793901e4d4079310164a4079210121680485601a1340084901a114008412640f4008391700d40083100a93220240 17 131071 7 127 11 2047 22 4194303
def cc_27_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x408a9b2a4ca9d65402e8857400a9a141279fc18f70e7b8035909a018c90e64802a108ad482c54002c 0x6d3c00b4b002d2804b47002d1804b4301293c01a4b01291c01a4301a8fc01a3b01a8dc00a3301253c0494b01251c049430164fc0593b0164dc059330064bc0592b01649c0192301213c0484b01211c0484301a0fc0683b01a0dc068330060bc0782b01e09c0182301607c0581b01605c0581300717c01c5e00717401b5b012d6801b59012d5c04b56006d4c01b51012d1c04b4693cd1404a5f01296c04a5701294c04a4f00a93404a4b01692404a4700a91404a4301290401a3f0168ec05a370068cc0495f01256c0495701254c0494f00e5340494b01e5240494700e514049430125040193f01e4ec079370064cc0592f0164ac0592701648c0485f0121740085b01216804857012158088553281500085301213c0484d00212c0484a0021240084801211c0484601a1165104400210c008410060fc0083b0220dc008330160bc0082b01609c0082301e07c0081b01e05c0081300717801c5d012d7801b5d012d3801b49006d0801b4100a97405a5900a95405a510068f405a3500e5740795900e554079510064f40793501a1740085901a154008510121340484a0121180884502211005b5a016d5801b4e006d3402b45006d0802a5e01696805a5600a94801a4e00693401a4c00692801a4600a91401a420068f801a3d0164e55b13100e4b64e12900e49559121016168058560220f40583501a0b40082901a0940082101e96807a5600693801a4d00e91401a4201e8f95a23200e5780795a01e558039520065380194d0065300194a0065180394500650a4c13e00a4e8029365644c80192e0064b40785a01e1580882d01e0940681d0020640681500204401c5f01317801c5d00715c01c5500714c01c52006d5e4f356006d5401b4f006d3801b4d01297c05a5b01695c04a5300693c01a4d00692c01a4701691401a430068fc01a3d0068ee4d2390068dc02a350068cc01a3101257c0795b01e55c0495300653c0194d00652c0194701e514019430064fc0193d0064ee4b1390064dc039350064cc0193101e4bc0592b01649d5712301217c0085b3a0168088570221580085300613c0084b00611c008430060fc0183d0020ec008390060dc068350020cc008310220bc0082b01609c0082302207c0081b01e05c00813016db20b36000a99205254016910c805482cda005b64016d1002a6c00693004a4431c15005b5a016d5802b4d834d2805b4600ad1402a5e00696801a5600a94801a4e00a93404a4a01291805a4501291001a420168fa0b23d0164e55613100e4b64712900e49553121016168058560020e40083101a0b40082901a0940082101e9b1a526000e591a015401e510c60546949a007a6401e9100396c0065300494431415007a5a01e95803a4d6a092807a4600e91407a3e5548c80395e0065680195600e5480194e00e5340494a012518079450125100194290c4f80293a00a4d95313201e4b9a512d01e168078560020a40082101a0740081901a0540081100717c01c5e00717404b5f012d7804b5d012d3c04b4e006d2c01b49006d0c04b42006d0405a5f00a9764925b82496405a5700a9564825391894404a4f01692c05a4701290c01a3f0168f61523b0168dc05a350068cc0795f00e5764515b6905640795700e556441539085440494f01e52c0794701250c0193f01e4f5b713b01e4dc079350064cc0792f0164ac0592754848c0885f01a1740085b0021640885701a154008530021440484f0221340084b39c1280884732411808845310110008430060fc0083b0220dc008330220bc0082b01609c0082302207c0081b01e05c00813006d3c01b4b006d1c01b4301293c04a4b01291c04a430068fc01a3b0068dc01a3301253c0494b01251c049430064fc0193b0064dc019330164bc0592b01649c0592301213c0084b01212804847012118008430060fc0083b0060dc008330160bc0082b01609c0082301e07c0081b01e05c00813006d3c01b4b006d2801b47012d1801b4300a93c02a4b00a91c02a430068fc01a3b0068dc01a3301253c0494b01251c049430064fc0193b0064dc0193300a4bc0292b00a49c0292301213c0084b01212804847012118008430060fc0083b0060dc0083300a0bc0082b00a09c0082301e07c0081b01e05c00813 17 131071 7 127 11 2047 22 4194303
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_18 (Nat.sub p 576)) (cc_27_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_27_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_27_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_27_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_27_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_27_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_27_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_27_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_27_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_27_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_27_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x25108800b4f92dab49c4a64b4732613e92c9c802d2e424b72125391c94c84946422b72115390c9f4845440168f1e2388f11a4784e23c2691e034005a1c72d163908800a4f00525c6c526256bb1295c8cca344a5462627f1313b8bc2644c4de29489161348a4aa4544d229029131338980fc4c05e252a000a4786d2643691a1f07f1024087c1bc369121b2510d92486c1200290e172730b93885c9a0028fdfa8aefd35a83d2ec1e5461027b0813583ca83f4d5a0d498fd25b8291ec144a5fa4b5043587e92bc0917a0468b021517e92b3f44be01478fd12b7fcab3f44a5fa24efe12c7ed1a3f448c01476fb9417dc260028ddf52a2f8a567c51f3e4559f125200a337b9a2bdc1100129ef5a387ac9c3ced2de8470f413879da180252de5492e3b5d71d2e3c4919c74a2eaa3f7551dbbc131d546eec34476d1a3b0951d9468ec02475519baa0bdd504ee3a5073db039e9b1cf4c0e825073c9438e8edcd688e436072136390951c94a0e412871d1980251dbd298de9467041fb84501c106ede9446f49e37a4d1bd028009436e51cb728e1b94680093f6362bb1ad6db34c0d996c6ccb031ad5d8d696c6b476352d354945ac47ad62356a9283545758d4acd413c634adb4a4f9a525ac695a68d2c31a55d9f8bccfb4567d28b1a5598d27ecb35a66ca832cd5996694cb3466592d32c9598d27cc9a4c64c9e31a4ed8d26ec813c6392231c4f18d2660093b61120b12d4189250c223b6192030c5418446ec204c0049bae8d6d81488bfa605fcb62e8d5d7c4a2be2455d0ab2ecd69792a0bb3565d92d2ec9597427cba12e00499ae44a16a696b81285a9a1ada8e56d462b52465ac92ad45280125eb413657da52cc5315f496b214c57d21ac24e561262af94657c970024ad5d69400927561a42b092158290ac1443ae2daa6d81534c0a996c54cb01d715ceb696a7a3a53d1b1d6d294d29a75b4652da61d6d0ceb496a2b4a515a328a8f54546a75a4a5051d2828d94129a75a464fd1e1d690d3b4749e2364ec969d68d0eb2b69b34a4d92526c518eb2b4759574be2f25ed752f68a97a3a4bc9d1d6559296b094a584a9242548e1294687594f49c9e246d11234b89194c48c9e1d652d1b2b48d95646ca32364f91b27a8d92e46c969d65291369089a484592422c8e1134688a12444c2e1d651d028b481456409ad21a9410d2a081356409a72144a1024728123141c9e2044e5022628104e40c2a204108eb28c8013c3c5a21fa8d0fd29878a543e51a1f4490f9288789643c4a61e24f0f1258792343cc921e4510f1028759433bc9e1dcd10eb03e763443ac0b80248c0109e6c34b361a39cc4a4d847672129361199c44f8d82767013e360999b4d28da4946d14a36c261b4518d82466c046004251ac4a4cc4a26a13e330a899ad80cd4c06696c33ca219a580cd2a8661230042394a8f4a546e6294b314a198a12cc508652a3530c0c94a50cc10325292b2fc1714a10cbd05c5282b2ec2e14cd14a64a45323a298a914c4e8a60bc5a0342982914c114ad49a569322b49515a0c8ad054530442ac2214c0e8a76a053b4429d2214c0d8a502600846289289445446b6ac503541ad2f8d696c9b6d84d96c26cb00d695c964a84b2442589412c4906b4a647b5a24ca811ed588f4b447a5623c948d68e48d6a83595f1acad910db0884d8442601acab906550832884193c20c9a0d654c7c4b4402501f12b0f85687c2ac3e13e1ac9c8f2910792903592f1d9a40ec5106b2563a3481ac938d8d206c490382381b11a0d85506c290361441ac918020fc692503323919c9e0cc4e4288b4324580a12f85096c5f8c02f96c17cb005095c5a4b82d244168940b4490284a628b5e159a20ac4d0516a428a5a14ca80a2958512521424113e2c05057c282b62546012936094980282ae2295c114a208a4f045268141530f12f082910414681e2520f0ad07c9403c2ac1e13e0a0a0872d40394b81412f0d92806c57028256193500c9280645402824e14a340bc920525702b468161240acaa05254029288141230041b84c544174ac0b95b089b00449b0172ae0b93f05c998309681d4a00c2560611f0308c8182b40c15605c948020bc1526200827011ad822980112d8023570111d8088cc0d4a202156015ad014540056ac02a5a0152b00a4e4052620213e0040f8048c80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 594 bds_27 (dagTraceF m_27 s_27 8 f_27) (cur_27 0) s_27 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 256 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_8 : treeBlockF 256 288 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_9 : treeBlockF 288 320 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_10 : treeBlockF 320 352 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_11 : treeBlockF 352 384 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_12 : treeBlockF 384 416 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_13 : treeBlockF 416 448 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_14 : treeBlockF 448 480 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_15 : treeBlockF 480 512 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_16 : treeBlockF 512 544 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_17 : treeBlockF 544 576 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_18 : treeBlockF 576 594 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nj_27_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_7 (fun _ h1 h2 => treeBlockF_at nb_27_8 h1 h2)
theorem nj_27_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_8 (fun _ h1 h2 => treeBlockF_at nb_27_9 h1 h2)
theorem nj_27_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_9 (fun _ h1 h2 => treeBlockF_at nb_27_10 h1 h2)
theorem nj_27_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_10 (fun _ h1 h2 => treeBlockF_at nb_27_11 h1 h2)
theorem nj_27_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_11 (fun _ h1 h2 => treeBlockF_at nb_27_12 h1 h2)
theorem nj_27_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_12 (fun _ h1 h2 => treeBlockF_at nb_27_13 h1 h2)
theorem nj_27_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_13 (fun _ h1 h2 => treeBlockF_at nb_27_14 h1 h2)
theorem nj_27_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_14 (fun _ h1 h2 => treeBlockF_at nb_27_15 h1 h2)
theorem nj_27_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_15 (fun _ h1 h2 => treeBlockF_at nb_27_16 h1 h2)
theorem nj_27_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_16 (fun _ h1 h2 => treeBlockF_at nb_27_17 h1 h2)
theorem nj_27_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_17 (fun _ h1 h2 => treeBlockF_at nb_27_18 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := nj_27_18
theorem lb_27 : LowerBin m_27 s_27 g_27 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xcccccccccccccccc
def s_28 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_28 : Nat := 0x444444c0c4c4ccc
def ep_28 : Nat := 0x808088000004008000040800040000800400080040000080c08080000000000000000000444444000404000
theorem epk_28 : ep_28 = edgePack 0xcccccccccccccccc g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 6, g_20), (m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_15, s_15, 5, g_15), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0), (m_19, s_19, 5, g_19), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_20
  · exact lb_11
  · exact lb_13
  · exact lb_15
  · exact lb_9
  · exact lb_0
  · exact lb_19
  · exact lb_1
  · exact lb_3
theorem sub_28 : ∀ b ∈ bds_28, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c40c6202300318008b41c5a022c0306206f67b3e79529aa6065241a900540109c084bc4a5a090b44850142802120509008401420020a0ce5404b4f1e0f0573401540001 0x124901d25000a8d00092401a05002a5c022d2808b460789681c25602293808a4206c8f81a2320125781915a060558049520065380894a022518019420024f80093a00a4d80093201a4b80692d0021680685601a138008420020b400825002074008190020540081101717c08c5b02315c05c5300ad7c05b5b00ad5c05b5300ad3c08b4b022d2802b47022d1808b4301697c04a5e01a96c06a5a01a95c2525601694c04a5201a93c01a4e01a92c06a4a01a91c08a4601a90c01a420028fc00a3e0028f40595f09056c2115701654c0894f02252c0894702250c2013f00a4ec0293707c4cc0692f00e4b40692b05c4a40692700e4940692301a4840085f00216c0085a00215c0685600214c0084f01a1380084b00211c008430021080083b0020e8008390020dc028360020cc0083100209c028260020940081f00206c0081700204c08b4a00ad1805a5e01694808a4a02291802a3a00a8d80495e016568059560125480194e022528089460065080293e0024e8009360024c80292e00a4b40085a0161580082d0020940081d0020640081500204405c5f01716c05c5701714c02b5f00ad7802b5b016d6802b5700ad5802b53012d4802b4f006d3802b4b022d2802b4700ad1802b43006d0802a5f00a96c02a5700a94c02a4f00a92c08a4a00a91c02a4600a90c00a3f0028f800a3d01657c0595b01655c0595302253c0894b02251c0894300a4fc0393d00a4ec0293900a4dc0293500a4cc1513100a4bc0292b00a49c0292300217c0085b002168008570161580085300213c0084b00211c008430020fc0283e0020f40082f00a0b80082b0020a4008230020880082100207c0081b00205c0081302c530029440204f0059380164d0069300288f002a340024900095c00e9b0122600445b00296800a590069600244f00293401893002a4401a4b000928002490009200020600681400ed100524c00a9100292c0024a0009240024800081801a050039240020a006c5e01b17408b5d006d6408b55006d4402a5d02096402a550349440395d002564009550025440794901e5040893a01e4d80085d0021680085900216003856002154008510021340084a01a1180084501a1100683e0020c80081a00e05804a340285400295c00a8d00093401a0500b35a024d5808b4e022d0804a5e0209680725601294801a4e02292808a4600690806a3e01a8f40894a022518061390144c40092d0024a4029250024840085a01a1580684e0021080083d0020d40082d0020a40082500208407c5f02316c08c5701f14c07b5f04cd6c1035701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f02292c08a4a00e91c08a4602290c03a3f03c8ec03a370388cc0695f0125780695b01a56806957030558069530125480694f0065380694b01a52806947022518069430065080693f0104f80693b00a4e80693700a4d80693301a4c80092f0024b80092d00217c0085b0021680085701a1580085300213c0684e00212c0084700210c008420020fc0083b0020dc008330020ac0082a0020a40082700e098008230020840081700e0580081501ed7807b52022d2808b4602292803a4600e8f403a350125780795a01e558049520065380894a0225180194200e4f80393d00a4b80092a00249800922002168068560020f400835002074008190020540081101f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c01a4e00e92c08a4a00e91c03a4600e90c01a4200e8fc03a3e00e8ec02a3a00e8dc02a3600e8cc0223200e57c0395b00e55c0395300e53c0394b0225280394700e5180394300e4fc0393b00e4dc039330024bc0092e0024b40085f00216c0085a00215c0685600214c0084f00212c0084700210c0083f0020ec008370020cc0082f00e0b80082d00207c0381e00206c0081900204c008120020465034f928d2e413478ecd0e3824f8dc92e2424786890e1623f7e48edf62377c08cded14f79852dc61476f050db813f6304ed831375cc4cd6912f5784ad5c1273a848ce904f00212cd704a32c11ca404600210c6a03f0020ec270370020cc1602f0020ac1402700208c0301f00206c0101700204c0001f 17 131071 7 127 11 2047 22 4194303
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe101bc0f740df9ebe037c02e035b81b701621ac405801af034c269015200a303440688050819c0b3606484a3cb450446887430d03190222202440009 0x2a5c7c4a01a54034944325e804a42292845233723a6446c12579f8ad3d156092a40653804a50094601284f04f8149d02936542641a4b834968085a0d0ac0613804210082d0104a02074040c80815010221a8d015ae3a350724b80e960352a03a500d2480e971b9283615c052b01a55014a82d1205a2400ad7035ac02b54686a00a97199280395c642a0c048178a62d1405e248b051160922d234092b8ac55004a20181401680c08d170ae069580d2a8a85400ca629144010301a050362f84c5e0d8b795168362b86c560d8a61314845af81b5b116ae06d4c05a780b4e0169b8c97f112dde257b24a61a93c152686a4b0d4921a91c152286a43a0482068fc451d88a37034673857e68adc9157882a61a53c1ca68694b0d2921a51c1ca28694376282064fc449d8893703266e04bda895b1127502460217c042d8085a010ae1a15804298084f0309c02134041f8183e01076020e404198083201062020bc041580827010460207c040d80817010260a4d0040c06c5e0b8ba22d740dac88b55036a20a974052c80a55014a2169242d2088a3a0b46c0e574c8ac839554c2a202174042d00859010b00a158042a808510109a021282c23008450d0881a0f804190082a0504c788e01d1a0693c322701e4d0349800a343a2700e4d0052602b6c466c0889b01d3403a640d4c0704a01c9206a3c01470028d005181b13807268020a0341202a44344700e8d01c9e0093801268024c0040c06814 15 32767 7 127 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc66c22bc3bc0b82a0c9e19e09e098398098092390155e5214283a43a03a03a02e62a224324020208c061060060003000 0x6c6c058d00b1930a306016cbe2c002d00041800b40054795c8c0152656240056b954d42e92e04a580d4a8129400d265c244b6251684900414068240d0895cd10351a561340d4a00e57298a80693cb06bd54d4845a508b46094bd5096a912b04a520349c02928052300a420d47c1a8f5d09eb31350725b444a41c92aa121010b41a1580c27008420107a020d40416808290104a02084041803c5c9e8b01b1501e280394c8628002160342a0795c0d2b01a551f8a806c6c078d00f19262304b26c944c002d00041800b4007279084c01ca641140074b90094240ae049580d2a8125400ca6471448c279144d0040c068140d08908912091a06924 12 4095 5 31 11 2047 19 524287
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc019803300581cb0016002a045400a80140227c0cc079605280a5004902910320063c0c10d339e6600bc217802b081a783008208000800000000000 0x8125a7f25601a4e01a427923e712320495e7e15a7d156049520094e0094a01946009427c13e0293a029366d1320192e0192d0085a068560082d008250081d00819008150081101a4c03a487a24401a40791480394400828068247734802b440194c02948761440194000818068147013001b4c7434802b4401b406f1200683c0083003a340193402a34019247023802a34008400094c0684c7234802b447124803a446f2340195c6e1540194c6d1486c144019400681c0081001c5f01c5b01c5701c5301b5f04b5e01b5b01b5a01b57a135601b5301b5200b4f00b4e00b4d9f25f9e25b9a2579525301a4f01a4b01a4701a4301a3f01a3d01a3b8e23901a3702a3501a3301a318c15f8b15b87157821530194f0194b01947019430193f0193d0193b7b139019370393501933019317812f7512b731276b1230085f0085b0085a0085706856008530084b0084a00849008470184600843008410083701836008350082f0682e0082b0082700823008220081f0681e0081b00817008130081201a4c6912803924008280194c6713c029340081808c5d08c5506b5606b5501b4e00b4a00b4600b4202a3d6823902a35542310393d66139039353f1310085d0085a0685600855068540184e008420183e0083d00839008350083200831008300083002c5c6445806c5402c5002a4c58240008580685405a5c06a5805a5454250 15 32767 7 127 11 2047 20 1048575
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe8be0be0ba2a6aa60a22a20a208ea8c18c08a18a08a08a053c5014463483403403021ca1c018218018004a021020001 0x128d200ba200e4c914900b91007200342c00841268e00b1a4eb6c01ed005d9007b04923802c69385b26cb00346c008c001d10022400e5c994a80393013244c24401c812e4a258920042806848038d24ca84a35a926ac03d3807a10265e914b52095813290064e00c9403918032100e3e01c7aee4e5c89881d2d8f25207495b4908045a068ac010f4021a8042d008520109402108045803eb803d6235aa00f50008b00d152052401e4401a98fc5201ea200d400683801042009c01d348a6d803da00fb200f60894d910981fc9c01d34068d80118003a20044801ab90c55006a6025488528803502109e41934008300d050069240250 12 4095 5 31 10 1023 19 524287
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe083800c083000b91ed44b20eb84ab0ea42a902944a112840a0067c19e067418856200860a14184061007f155a92da4ac229081e20604006 0xc5e00c5d06b5908b5107b4d08b450395d0695a06956039550794a079460793e089320792eb71220385e0385d0384e0084a00846048420183e0883a0883601832bf02e0282a02826b30220681e0681d00c5e00c5d08b5e08b5207b4d08b450695a069560794a079460193e0393d03935019320792eb61220885e0685a06856088520484e0784a07846048420383603835bd02e0282a02826aa0220181e0181d05a340793405924bb05ca80540183ca70340392406854b00440382403924af044018240292406854ae0440281402924ad0440181400b4804b400484c008440183cb4034059240485c0382c0281c0381403814028140281400b4900b41b124da82450494e079420593eb0132af12a059260484e058420783eae032ad02a078260381d0281a0281603815058140484cab04400a4400b4006b58a935004b4ca8344a724400c5e00c5d05b4dba34505a5eb925204a4e04a42b823a05a360795eb71520494e04942b613a079360392d0292a029260392505924b505e0685a06856b30520484e0584d0484c0584a05846b2045ac044048420183eaa03aa6036018320382e0382d0281e0281d00b4f00b4e00b4d08a4f06a4b06a4708a4304a3fca23d08a3bc9237c423504a330594f0694b05947c21430493f0593b05937049330592fc012b05927089230784f0684b06847be0430483f0783b07837048330782fbc02b07827088230781f0581b05817a501304a4400828049440081801c5e01c5d01b5d00b5900b5500b5101b4901b4102a5d9125902a55a32510395d7e15903955a21510085d0085a00859008580685600855008510084d0084a0684600845068440083a018360682e008220681e008120085802b5c01b58a035401b500085806854 14 16383 6 63 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc82fb82fb80fb80fa82e923d4a9c127c100afa3af809e239c839b039a819a80988497038f1062d94fa63ca63c013a0439813784202f20001020100000200000 0x3a340193402a3401924db04c0084004b5e04b52de34a05b4604a5e04a52dd24a07a4603a3d02a3a02a3603a3505a340495e0595a05956049520194edc14ada146019420393e0393d0292e0292d05856008550083d008350082d008250081d00819008150081100b4f00b4e00b4d06a4f06a4b06a4706a4304a3f04a3d04a3b04a3708a3504a330594f0594b05947059430493f0493b04937049330592f0592b05927059230684f0684b06847068430483f0483b04837048330782f0782b07827078230581f0581b058170581304b4fe834be734704b4304a4f05a4b05a4704a4305a3fe523b05a37e32330494f0794b07947049430793fe113b07937df1330792f0592b05927d912300847d8046008450083f0083b00837008330082f0082b00827008230081f0081b008170081305b5a05b5605b4e08b4202a5e00a5a00a5600a5201a4e08a4a08a4601a4205a3e06a3d05939d21310392dd612903925ce1210085a058560684e008420083d0083a02836008350082d0082a008290582600825048240082107a5a07a5607a4e08a4207a3ed12320395e0095a00956009520194e0894a0894601942d413e0293a02936ce1320692e0692d0085a068560684e008420082d0082a03826008250081d0081a008190681600815048140081103a34039340681402a34029240681404844009540194ccf1440481400c50059240085802b6cd236003a6cd126005a34d016c0696806964ce1600495ccd154008580681c00818068140081000c5f00c5e00c5d06b5f08b5d06b5b01b5906b5706b5506b5301b5104b4f08b4d08b4b08b4708b4504b4305a5f02a5d06a5b06a5905a5702a5506a53d525104a4f05a4b05a4704a4305a3f08a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0893b07937089330792f0592b05927cc1230085f0485e0085d0084f0484e0084b0084a00849008480084300842008410083f0683e0083b0083a008370683600833008320082f0682e0082b0082a008270582600823008220081f0681e0081b0081a0081706816008130081204b4f08b4e04b4d08a4f01a4b06a4701a4304a3704a3608a350594f0594b05947059430493f0493b04937049330192f0592b05927019230784f0684b06847078430483f0483b04837048330182f0782b07827018230581f0581b058170581301c5d00c5906c5500c5101b5e01b5d00b4e00b4d04a5e04a5d08a4e08a4204a3e04a3d04a3c01a3904a3201a310295d0595902955059510493d0593905935049310592d059250385d0785903855078510483d0783907835048310782d078250593405a5405a340193c049340783407954079340183c0483401b4f00b4b00b4906b4708b4300b4104a4f04a4e04a4d08a3f08a3e01a3b06a3701a3308a320594fc814b05947c71430593f0693b05937089330192f0592d0892b0592705925019230784fc604b07847c50430783f0683b06837088330182f0782d0882b0782707825018230781f0581b05817ba01300c5e00c5d06b5908b5105b4d08b4502a5d06a5a05a5602a5505a4a05a4605a3e08a320295e0295d0294e0094a00946049420193e0893a08936019320592e0692d05829b90210381dc301903815b301100c5e00c5d08b5e08b5205b4d08b4506a5a05a5605a4a05a4601a3e02a3d02a3501a320895e0695a06956089520494e0594a059460494202936029350192e0192d05829b80210381dc101903815aa011 16 65535 7 127 11 2047 20 1048575
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb282b280b084b001b000af81ae03ad02ac02ac00ab81ab80ab01a983a48aa480a401a106a0819e8474d44ecc409c321d3200241c2400191619000b1c0b000016 0x3e8511e6028fe2347c8aa3f4531e4028fa1347d0923ec8d003298f91440151a0024d005468009247989a3cc491e84680194c790a23fcd10034b8fc25402cb63e0591ee298f613c7a896002061e2028ef13c771a2014530342780092c0041401a09001020ec3440049601a0700102005c5faba2dd4915c0b8a602b5f03daf016d6c056ae05b5303da900ad3ea26974e34a015a3d30d1a9468603a5f02d2f01e96c074ae05a5302d2900e93e924974424a01d23d0091a7c48603a3f01d1e80a8ec0547402a370151b00e8d6744680595f024af4e456e6a2b534157970ab01654c092a52814f00ca748852e3429512147808a33c050c032840393f01c9f00e4f40525e0292e0149681617c010b6d905a6602ba94158010a66b04f004258a011c010861f03f0041d80a0dc010660e02f0041580e09c01046ed01f0340e80206c01032eb0170340a80204c0102200c5f0062f003174096be04b5d025ad812d5c116aa04b53025a7812d340969601b49025a3822d140968601b410252f81296c094ae04a530252780a9340949605a490252380a9140948604a4102d1f8168ec0b46e05a33024af81256c092ae04953024a780e5340929607949024a380e514092860494103c9f81e4ec0f26e0793302c978164ac0b24e059230042d802168010b2008570242b00214c010a20084702423002115b00880083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102604c5e00e2e807154038a404b5600daa806d380369a01a4d02d228068f40b47202a3500d188065340f28a0193d03c9c80e4d403262048560042a8021340108a0083d0041c8020d40106201c5e00e2e812d78096ba04b4e00da4812d080368202a5d02d2c80a9540b4a205a3d02d1a80e5740f2b20395503ca881e4f40f26a0085d0042c802154010a204846004228221100107a0083502dad016d580369c02b4d015a2806d08094bc05a5a02d2b0129480548c02a4500d1f0068f40b272de13101c96b984a40724adc12102c2b0021540107a00835004168020a40104a0082100da6806d280368c02b450252f0069680b4ac01a5200d270069340b47c01a3d00c96b904a40724a0192102c2b0021540105a00829004128020840f4b407a5600d2700e9340748a01a4203d1f3748c8092bc0795a03cab0125480728c039457109f00a4e80526cdc13200c970064b40f0ac00855004168020940103a008190040a8020440349a01a4a00d2300e914092bc0195a03cab0065480329c0194d7009f0064e80526c0193203c970064b40f0ac008550040e8020640102a00811 16 65535 7 127 11 2047 21 2097151
def cc_28_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40600b0017829c84e027013809c0481a4011c17663909a0ad006803401808b435a02b09580ac05212901402a004c10680300006 0x20e28800934850a2002490092bd2115a900ab01254a3e28d0b1458f09f4744f63825d1b12d6e02d2a81580d03a008190340a8020462e49002a448b11c3f84c228098008408a09200ed60056a9193480152c00e952304911523400cae42c521f82811305c0042801a0f00106003a50014a801a170010a0a8044025a84389421a2a0a7044004a641c4f21425800a4c850940025320e27800b4c8182a01a130098bd1145a8822b01314a1e6b50c356859a73d4d340349a03a4900d2280e906124730823100ca680a5240328a029418309cc144c5b40b4a60568202701a1340d0980084903422c0810801082008403701e8a40d5fc4880595c7d8aa4004f001030f4014 13 8191 6 63 11 2047 21 2097151
def cc_28_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd62b28cca0308893be2c8890a1c28509a1d5b356425805504510d3831ec07801e007801e006c3112844010043c10c0c24303180c00204002 0x1da23dc930054893f23c00cae41455003258f5128014920064800949c04a420151b00a8d40b294059469589ec584d62e25b2a12502c250161180949c04a428b91d4f08d80524c0292502c250161180b69e05b4b02da3816d0c0549e02a4e0152580a91c0548604a420151f80a8ee7a47402a370151b00a8cc0b29e0594b02ca501651c0b28c059439489fc984ee2a26eff1330149780a4ba7625a0584f004258161280b08e05846004219bc0fc01076300370041980a0bc010560282700411bb807c01036ec01700409816d100b4d93326401d2600a8f00f2980593c0249600e8d00326802a3400c9201a1300108004b5e025a94e0d280b68c04a5e025294dc9280f48c03a3d0151d00a8d80746a05a3402cab4cc5540329d2114a9b0a30065080b27c0793d02c970164b40b0b4058560340e8020640d02a00811015b600ed800f6a003a6c015300169400b4680496c998ac016540072780292c5902a0168d0012b8b105400e280168d00f26805924014a800e4915e08803a50014922b4112668bc05c5d991ae806d66206aa01b5102da6cc4d14094bc02a5d01d2c80a9540f4a403a5101d280129380b49204a4202d20cc08e80b46c0495e01cae80a564072aa05952014a880a5400929c07949024a10165065e2740793601c9680a4a80524c0392502c9201a174010b206855004288161340b0940584666822ab0112564912a2380151a4b4d600769002b449612c00a9200748929234928ac0065423e2892713c7e8a200a8d20e288009340151a42851001249263449292e42c952482992313c00c962ac1100d09800840 14 16383 6 63 11 2047 21 2097151
def cc_28_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4d194216c506b026a0269816882620d60045e045d815b8453904e0b4d814d803e9e3e012f9d2e82298a240b2283218221012100121e110210020f81011d0002 0xb8be05c5b02e2b81714c056be02b5e015ad80ad5c056a605b52015a780ad2ece69402b47015a300ad0c074be05a5b02d2d00e95c0b4ac05a5301d27d9492c0748f632430151f80a8f80747a02a370151a80a8cc054640295f024af00a56c052b40295702cab00a54c052a40294f00ca700a52c0529402947b00a300a50c03284029370149b00a4d40525f5f12e0149681617c010b60585a02c2b816158010a67504f004258d411c010860283f0041d80a0dc010660f02f0041580e09c010460281f0140e80206c01032028170340a80204c0102205b5a015ab00ad340568a04a5e02d2d016958094a402a46015228068f80547402a3600d19016568072ac0394d01ca280a4f8052720293201c98cf44c00725a0192901c928064840b0b405856034168020a40d04a0082102e2f81716c0b8ae05c53015af80ad78056b605b5a015ab80ad58056a604b52015a7806d38056975d34a015a380ad180568601b420152f80a96c0b4b402a570152b00a94c0549e02a4b0152380a90c0547e02a3e0151e80e57c072b60595a01cab80e558072a60394f01ca580e51c072860293f0149f00e4f40525e0292e0149580a4a4052460292201c90ce84800b0be0085b02c2d01615c0b0ac008533982780212c6208e008430141f81a0f401076008390141b80a0d40106600831014178020ac0504e0082301c0f80206c0702e0081301d1a0064d0054680192400ca601a0f00106005b54ad9a400ad100f4a95a24801d220168d0032b90f15400ca6564522b028801940025a200e8d21c288039340252200a8d21a288029245d82200655009288008180340a00adb2ac6c005b4401d365549800f48805a34aa0b64845a2202c953160024ae4c4550032990c1445d02a00b1500549002a449191c00e8d0032b90915401c9e0064e003268f513001d1a012d78096a402b46015a28169780b4a54824aa192300e8f6a04754f23601d1a80e8d2702b53015600ca74b45363228a0194201c9e8064e80326c0393500c9a00a4b80525ade05a5c02b01a0740d02a02a440162f0131480b6b405b56015a752cd340b4bc05a5201d2680a9280548c02a450152251c8ea8446c0595a02cab00a53a9a29a0193e00c9900a4b80525a0585a02c2b00a138050840681d0340a80e8d0032694b34c015223d88e0074680195c840aa0064f1ea2700393400c9800ed500769803b449212600a910032b906154014960064a003248f51200151a0064d00324802a4400c9200a8d00f6bc07b52a41a551cd18094bc04a5201d2300e9168c47a02a3a0151b5148d4054693715a978ab00653a5829b1814500ca100e4f80727a0292d00c950064980524a019246e82d2d81580d03a068150152200649005688019200152200f178098a407b5a03dab00ed3a7e69a07a5e03d2900a9340749403a460152280a912864754223603cad01e5580729d4114d00c9f0064c80725c0392d03c2d01e1580709c038420340e81a0540546801924 16 65535 7 127 11 2047 21 2097151
def cc_28_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd78ad505d481c421c381c380c301c300c281b39ea59c804b80007b897b8077097681768066a066015c1433d13301291429002489248020091f811f800fa0001f 0x3a6cc01305fc5b0032d00296400cb0012572f82a97813c0149a00695009488039240041401a090038a001c5e00e2e806d74036b201b5500da8806d240368202a5dbb92c80a956fa4a207a4dbe12280e5740f2b20395503ca881e5240f2820193d00c9d0064d80726a0685d0042c81a154010a20784d03c2501e1181108a0884400d1a5e4540052b97a35abc1ab006d380368404a5ebb92d5d8958094a401a4e00d250069180348401a3e00d1e8065280328d641397b89880a4b638252029257a890b80168110ac0883d0441a81a0b401052068250041081e968074ac01a4e00d2680e9140348403a3e9f9190125780f2b407956024a90065180728b1e13e0149d00a4d9ea2640192e00c9681e1680f0ac0882d01c1281a07401032068150040880717c038b601c5700e2981ed7f046b77e35703da9806d3c0369601b4700da180e97c0f4b603a5703d2980693c0349a01a4b00d2500691c0348c03a4501d1fd8c8ec0746f3e23300caf812578032b60195a00cabdec558032a60195200ca78065380329a0193fba89f0064ec03274019370149b0064cc032640192fba0970064b40f0be0085b6f82d02215c110ac0085300c2780212c0308e008430441f8020ec1106e00833044178020ac0704e0082300c0f806074010360081900c0b81a054010260081100dae5b8d529669801a3c7a91c0068d0074617212801c9200b150036b96d35401d1e0068e23c46801a30b809400e4900149804c5e03e2d01f158098a407b5a03dab00ed380769a07a5a03d2b006935ea49201a458f120db88e6da4620294d00ca480a514032820393d01c9a80e4a4072420785a03c2b01a1340109206845004208020e4010620394403dad01ed58074b407a5600d2700690a7e47c03a3d024af0125480728c039450149d00a4d80724d6b12503c2d01e1580705a0682502e2f81f16c0f8ae05c53015af816d6c0f6b402b5703dab016d4c0569f7134b015a3dbcd0c074be04a5e01d2d80e968074ae07a5601d2980e9480749e01a4e01d2580e9280748f6c24601d218069080747f5f23e01d1e80e57c072bc0395b01cab80e54c0b2a40394f01ca5da85280728e0394601ca180a4ec05274039390149b80a4d807266039310149380a4980524a0585f0042d81e1680f0ae07856004299e013c0109638047004218800fc01076028370041980e0bc0705a0082b0041480e09c0d04a008230041080e07c01036038170040980a910096bc04b52015a300ad140b4b405a5601d1e80e8d4052b40595600ca700650ad026c02935a589700a4b40b0b4058560140e81a054034b9622549f91e598530052880192c7a8940064900524003b5400d2e584952c829802944014960064a23824801920004a60131780b8b405c5602629016d680b6ac02b4e015a680a9340349202a4500d2080a8f40546a0595a02cab006535ea292019458e0a0d884e6c22620292e014910161680b0ac0684d0042481a11401082008390041880ad780b6a54b34a015a300e9780b4a53f24a01d2300e8f40547402a360151a80a8d0092bc0595a02cab0125480329cf514a8f8a30065080527c0393d0149700a4b40b0b4058560340e8020640d02a00811 16 65535 7 127 11 2047 21 2097151
def cc_28_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa1aa706a681a680a601a581a501a500a481969c9582948291078e068e008d818d018a856251551a540253814e0b4e004e00468f31aa06570306030000850001 0x3428bc07c5d01dae806d64076aa01b5103da6e80d14054bb972590152ae7c944072ba0195901caa8065440f2920794101c9e80e4d40d0ba008590342a8021440f09407846a312000e8f003461941488e8a000a4d0094699b1500051a002100052b99c35acd1ab664d2b3068c04a5ecb92d658958094a401a4e01d2500e91803484f523e8e91ed984e6482620292d00c9480a49403242e205a5e82b0020e4010620682d0041481a09401043901340040c00a8d0012499424c0152258855326278f512c0040c0220500749801a40a2918478530052718f130c809e0024923a4998f244830aa6384f00525807c5f00e2dedd15c038a607b5fdb1adec8d5c0f6a601b4fd89a5ec0d1c0368603a5f03d2debc968074afa925603d2980693c0349c03a4d01d2380e9140348601a4201d1fda88faca47603a37a4919d108c80f2be0495ed38ade9056b442af9e15603ca98125480728e0394601ca2e744ff2a27d9213b0149d6444dc0526d8d1338d0990064bc0325c0192d03c2f80216dc20b4088575e02b00214c0309e0084b0442380210c1107e0083b0441b8020cc1105e0882d0041580e09c1104a008230440f81a07401036008190440b81a054010260081103daf01ed4b14695873460252f01e9680f4ac04a5200d273d492a3e48c01a4201d1f00e8f40727a0393500c9680a4a40324a0292103c2d01e1580d05a008290341280208401468039340042000ad73146a002a5c01d2c00a951ea4a143130c489400e490110b80085001e2e00b160058a91f4500152661c900034600395cc30a80064c2842400885c004280221300108006b4f035a581ad280d68e07b46035a181e93c0349607a4700d2181a8fc0147606a3700d1981e53c0f2960794703ca181a4fc0d27606937034998064bc112560892700c9180e13c070960384701c218060fc010760383701c198060bc070560382700c1180e07c070360381701c0980f17c078bc03c5b03e2d00f15c078ac03c530262901ed7c036b607b5a03dab81ed58036a603b4f01da75d0d340f4be07a5b03d2b81e94c0749e02a4d01d2580e9240748e02a4501d21e2c9040347f8823bc291b8068cc072be0395b03cad00e55c072ac0395300ca78065380329a0193f00c9f00e4ec072720193300c9900e4c40725e0392e01c9580e49c072474012203c2f80216c0f0b40785703c2b00214c0709e0384e03426e10130010960084901c2380e1140108603842004208021000307e0083b0441b8020cc1105e0082b0441380208c0703e0881d0040d80e05c0702a00813bd0a600a512ee2780193802c9a0064c3024880495cbc89e00a4d0052480295c 16 65535 7 127 11 2047 21 2097151
def cc_28_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf42edf2ab2d99fa689ac73ac4b51460a418940033f813f013a893609308b24192283228022801d8a1d80131512810f860f800f01061205810207018101010002 0x969e04b4b025a3812d0c0549e02a4b0152380a90c0547e02a3b0151b80a8cc0729e0494b024a500e51c0928c0494301c9f81e4ec0726e079330149780a4b805256029270149180a4880909e0084b0242501211c0908c008434181f8020ec8a06e00833014178020ac0504e0082303c0f80206c0702e00813025a7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0728e0494301c9f81e4ec0726e0793301c978164ac0724e0592301c2780212c01094048470042301210c0d07e0683b0341b81a0cc0b05e0582b02c1381608c0d03e0081b01c0b81a04c098be04c5b0262b81314c096be04b5b025ab812d4c0b69e05b4b02da3816d0c074be03a5d0252d812968074ae04a5601d2a80e93c0f49603a4703d2180e8fc0b47c05a3b01d1b8168cc0b4640395f01caf00e5740929e0194e024a6f14530092960494a024a3f105180928bc0144024a18065080927e0593e0249eefc4f0092760293a0249b80a4d80926bbe134024998124c80925e0792e0249681217c010b60485a0242b812158010a68204f0042591011c010860583f0041d8160dc010660782f0041580e09c010460481f0240e80206c09034008190040c01205c0902c06815de80a00204c0102207b5e03dad01ed580f6a401b4e00da5006d180368404a5e03d2d01e958094a401a4e00d250069180348401a3e00d1e8065280328c0393d01c9c80e4d4072620392d0149480e494052420785a03c2b0220f401072088350041881a0b4010520682500410806d3c0369601b4700da181e93c0f49607a4703d218068fc0347601a3700d1980e53c072960394701ca18064fc032760193a00c9b8064d8032660392f01c9580e49c072460784f0042581e1280f08e07846004218060fc0107601837004198220bc01056088270041180e07c01036038170040980ad3c0569602b47015a180693c0349601a4a00d238169180348601a3f00d1d8068dc034660394f01ca580e51c072860293f0149d80a4dc052660192f00c9580649c032460584f004258161280b08e058460042180a0fc0107602837004198060bc01056018270041180e07c01036038170040980717c038b601c5a00e2b81f158038a601b5f025af006d6c036b401b5703dab006d4c036a401b4f00da7006d340f4be07a5b03d2b81e94c0349e01a4b00d2380690c0347e01a3d00d1d8068eb76473ba23800d1b8068d80546bb923400d198068c4072be0395b01cab80e54c032960194a01ca480651c0328c0194300ca08064dc0326c0393501c9780e4ac0724e0392303c2f80216c0f0b40785703c2b00214c0309e0084b00c2380210c0307e0183d0041d8020e40306e06835004198020c41105e0082b0441380208c0703e0081b01c0b80204c074d9a826001cb601e5a0072c804960024ae680550072880885403d2600e8f26e4619c14c014a265c4f00b270059349089866c8f00546801924014ae00a4d0074d9b526003d1e6d05b0052d002964d98b06684f00526948240c711c00e8d3322980294401c9e00a4e005268f513001d2e64c9428e4600395c014ac00a551ea2a19813c0149a022170010a004a5e03d2ee8c954094a403a4601d2280a8e80546c0395601caa8065380f29a0794500ca101e4fa6e2640492d00c950064980924a0192403c2d01e1580d03a068150149c00a4d00b249ad23dd611a812538092840393601c9a80a4a80b24c0784a03c2300f1780f8ba01b5900da880e978074b203a52d7128eac940072bdaa15d024a70125080726c039350149500a4980d0ba0385503c2501e1180124807a6cd093200e9500f2a9a813c024960024900749a03a4503cab6845540f28c07945d309f00a4e80526d2113203c976944b40f0b4078560340e8020640d02a0081101d220069a0074c9a3258024b66845600f2a003944004ae0031400349803924 16 65535 7 127 11 2047 21 2097151
def cc_28_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb180ae86ad82ad80ad01ad00ac81a907a802a80090308e838e018d818d808d0188898880860585818501850084817f8a5653412a2d282d002d002c02152e002a 0x7708c00529003944d609c77813001081db244ec81276c8d3b2469dc3440252e7689539225003924004147600903a25003924025a781ed2c0f68e04b430252781e92c0f48e04a43f011ff7c8efba46fd723301ca780e538072960394701ca18125080727e0393bd589d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c0909e0084b03c2501e11c0f08c008434401f8020ec9406e00833eb0178020afaa04e0082301c0f80206c0702e0081300d1a7404e00726802a4c01c92740940056d9d3360e913600e9a0074c9d126002c9c73c4a007249cd3440252e00e8d3922500392401526007143924a002b6ce61b072c9b0034d003a6400d30012973944a9c812801c9200f17c078bc07c5d01daff90d74076b601b5901dab80ed54076a601b51025a781ed2c0f68e04b4301d2f80e978054bbe325c01d2d80e964074ae02a5501d2980e94bc24a3d42500252781692c0b48e04a4302d1ff388ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393bd489d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c070be0685d0042d802164070ae03855004298021440909e0084b03c2501e11c0f08c008434381f8020ec9206e00833108178020ac0b04e0082301c0f80206c0702e0081300da7806d2c0368e01b430252781292c0948e04a4300d1f8068ec0346e01a3301ca781252c0728e0494300c9f8064ec0326e0193301c978164ac0724e059230242780212c09094048470242300210c0307e0083b00c1b8020cc0b05e0082b02c1380208c0f03e0081b01c0b80204c078bc01c5a00e2b00f148096bc04b5a025ab012d480969c04b4d015268169240548a05a4102d1e8168e40b46a05a31024ad0125580329a0794900ca281e5040727a0793901c9a81e4c40b25c059220242d0121580d09a00849034228021050c07a008392381a8020c407299c214001da7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0793b01c9b81e4cc0725e0592e02c9580e49c0b246059220242780212c09094048470242300210f8607e0083be081b8020cc0b05e0082b02c1380208c0f03e0081b01c0b80204c0969e04b4b025a3812d0c0949e04a4b0252380e90c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0793b01c9b81e4cc0725e0592b01c9381648c0909e0084b0242501211c0908c008434201f8020ec8c06e0083302c178020ac0b04e0082303c0f80206c0702e00813 16 65535 7 127 11 2047 21 2097151
def cc_28_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc64e6261b13018901c342d7946a2353c2a886bc3815fb42ef9c7780b80797596ab9e4b551b944db026d8034849a204d10065861f278f80062341c2a0d0200abc02060002 0x1ec25a73c9598e24a6249197223e48c8c80495e7ac569ff1560125480194e00a528029460065080193e00a4e8029360064c8f512e46c4b4e605a304158008290020840681d0020640681500204402b48006d011c23c53c5000392c7ec481fc12c46c8e1fb2344245519914c00e4f005c5f00716e1545700714c02b5f016d6e1435a00ad5e0e356016d4c01b4f006d3802b4d00ad1c02b45006d0c01b4201697c04a5e83096e0925a81c95e0325601694c04a5200a91c02a4600a91401a3f0068f801a3d01657dea15b73855c0595300653db114b62051c019435c44fc0293b59c4e4029375444cd4e1318084bc0392d8004adfe1297f449c039257e848d1a12101617c0085b394168088573001580085300613c0084b02211c008430220fc0883d0020ec028370220d4008330220bc0682d0020ac0082902209c0682500208c0082102207c0081b02205c0081301697805a5264c9298624600a8e802a360125780595a01655804952006538f514a47c5180194200a4f80193a0064d80293200a4b80292d0161680585601a0740081901a05400811016d3c05b4b016d2805b47016d1805b4301693c01a4b01691c01a4301a8fc00a3b01a8dc01a3300a53c0294b00a51c029430064fc0093b00a4dc029330064bc0292b00a49c0192301613c0584b01611c0584301a0fc0683b01a0dc068330060bc0882b02209c0182300a07c0281b00a05c0281300b17c02c5e00b16c05c5a00b15c02c5600b14c04c52016d7c01b5b016d6805b57016d5801b5300ad3c02b4e7ccd3402a5f00a96c05a5a00a95c02a5600a94c01a4f00693801a4d0068fc01a3e00a8ec02a390068cc01a3200a8c40595f01656c0595701654c0294f00e5340294b00a5240294700a514029437e05040193f6c04ed851370064cc0292f00a4ac0292900a49c029235304840585f00216c0585a01615c0585600214c0284f00a1380684d7dc1300084b0021240284700a1140084300a108008410021000183f0020ec088370020cc0282f0220b40082b00a09c0282500208c0881f00206c0881700204c01954012510029340020600681400717801c5d006d7401b59006d5401b51006d2401b4100a97405a5900a95405a5101692405a410068f401a3a0068d802a3500e575e815900e555f5151016535ca14501a1740085901a154008510161340584a0161180884502211005b5a00ad5801b4e006d3402b45006d0804a5e01696805a5601294801a4600a91401a3e0068f40293952c4c40392d4704a4039253d44840585a0161580883d00a0d40682d0020a40682500208402a5c006d2801b467a4969c825600693801a425c08f8f6232012579e815a7c8558049520065380194a006518019424784f80293a00a4d8f51320064b80192d390168088560220b40882501a0740081901a0540081100717c01c5b00715c01c5300ad7c05b5b00ad5c05b53006d3c01b4d006d2c01b4a006d1c01b4600ad1401a5f01297801a5b00696801a577d095801a5300694801a4f00693801a4d0068fdf323e0068f40595f79c56dc715701654c0194f00652c0194700650d6f13f00a4ec029375284cc0192f0064b40192b7c44a40192700e494019230064840585f00216ce305a02215c0885600214c0184f00212c0184700210c0883f0020ec028370020cc0182f0060b40082b0020a40182701a094008230020840881f00206c0881700204c01c5d01316401c5501314403b5e00ed7404b4e012d0802a5d01696402a5501694405a3d0168d40395d006564039550065440494a00e5180393d00e4d40392e0164880685d002164068550021440484a01211804b4f002d2c00b4a012d1c00b46012d0c04a4f01292c04a4701290c06a3f01a8ec06a3701a8cc0494f01252c0494701250c0593f0164ec059370164cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec038370020cc0382f00e0ac0382700e08c0381f00e06c0381700e04c03c5f01317803c5d012d7c04b5b012d5c04b5300ed3c03b4d00ed2c01b4900ed1def34500ed0c01b4101297c04a5b01295c04a5300e93c02a4d00e92c05a4900e91c02a4500e90c03a410168fc05a3b0168dc05a3300e56c0495a00e5640395700e5580395300e5440394700e5180394500e4fc0393b00e4dc0393300e4bc0392e00e4ac0392700e48c0592201217c0085b012168048570121580085300e13c0384d00212c0384a0021240084800e11c0384601a115ee04400210c008412300fc0083b1380dc008330160bc0082b01609c0082300e07c0081b00e05c0081301249005a487b08e003a3400a5213814001e4f1eb13801e4d121130006491e923800e8d00193c7a04e0079340064c004c5f01f16c07c5701314c04b5f016d6c05b57012d4c05b4f7a8d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c07a4b6bc92803a4701e91807a4300e8fc05a3b0168e803a370168d807a3300e55c0395600e5540794f0065380794b6905280794701e518079430065080793f01e4f80593b00a4e80593700a4d8079334d44c80492f0124b80492d01217c0085b01e1680785701e1580085322c13c0084b13411c008430900fc0083b0160dc0083301e0bc0082b00e09c0082301e07c0681d00206c0081901e05c0681500204c0081100717807c5a01f15801c5201ed6807b5600ed1803b4500a935e524900a915d124100e5340194900e5140194100e4f40393501e1680785601a1340084901a114008410020e40083100ad3c02b4b00ad1c02b4301293c05a4b01691c04a4300a8fc02a3b00a8dc02a3300e53c0394b00e51c0394300a4fc0293b00a4dc0293300e4bc0392b00e49c0392301213c0084b016128058470161180084300a0fc0083b00a0dc008332240bc0082b12c09c0082300e07c0081b00e05c0081300e901cd23001a13000840012d7805b5a016d5804b52016d39d334a016d19cc34200a97805a5a01695802a52006939d124a78891801a4200e8f803a3d00e578049526b85280394600e4f40293a00e4e40593800a4d80393500e4d00393100e4b40292a00a4a40392600e4940392400a4840585a0161582303d0020e4058350020c40682d0020a406825002085ad1480164e0039347404a003924 17 131071 7 127 11 2047 22 4194303
def cc_28_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fd742aa9e75cdeaa592ca7c991258732c256891628723239001bc18de006f00328a140a89e04490c2401120006c48350217070b40858042a04081a024380e08010c0001 0x2b4f012d2c04b47012d0c02a4f01292c04a4a00a91c04a4601290c02a3f0168ec02a370168cc0494f01252c0494701250c0793f01e4ec0793701e4cc0592f00a4ac0592900a49c0592301e4840484f00212c0484a01211c0484600210e2103f0020ee1f0370020cc0582f0020ac0282700208c0781f00206c0781700204c04b4f012d2c04b47012d0c02a4f01292c02a4701290c02a3f0168ec02a370168cc0494f01252c0494700a50c0793f01e4ec0793701e4cc0592f00a4ac0292701648c0484f00212c0484a01211c0484600210c9703f0020ec5b0370020cc0582f0020ac0282700208c0781f00206c0781700204c04b4f012d2c04b47012d0c02a4f01292c04a4a00a91c04a4601290c02a3f0168ec02a370168cc0294f00e52c0394700e50c0393f00e4ec0393700e4cc0392f00a4ac0392900a49c0392300e4840484f00212c0484a01211c0484600210c9603f0020ec5a0370020cc0582f0020ac0282700208c0381f00206c0381700204c04b4f012d2c04b47012d0c02a4f01292c02a4701290c02a3f0168ec02a370168cc0294f00252c0094a01251c0094601250c0693f01a4ec0693701a4cc0592f0024ac0292701648c0484f01212c0484701210c0783f01e0ec0783701e0cc0582f00a0ac0282701608c0681f01a06c0681701a04c04c5f01316c04c5701314c02b5f00ad7404b5b012d6802b57012d5802b5500ad3c05b4b00ad1c05b4300a97c02a5e00a97404a4f00693804a4d88c93004a4b01292804a4788891804a4587891004a4300690804a3f0168f804a3d01257c0495b01255c0495301e53c0794b01e51c079430164fc0293b0164e4029370164cc079310124bc0392d0124ac0492a01e4a61d12801249c0492600e4961c12401248c0492101217c0085b012168048570121580085325413c0084b16411c008430160fc0083b00a0dc008330120bc0482d0020ac0482a0020a40082801209c0482601a0961b02400208c0082101e07c0081b01e05c00813006d2801b4601697805a5a01695805a5200693801a4a00691801a4200a8f802a3a00a8d802a320125780595a016558049520065380194a0065180194200a4f80293a00a4d8029320064b80192d016168058560220b4008290220940082101a0740081901a05400811006d3c01b4b006d1c01b4300a93c02a4b00a91c02a430068fc01a3b0068e801a370068d801a3301653c0594b01651c059430064fc0193b0064dc0193300a4bc0292b00a49c0292301613c0084b01612805847016118008430060fc0083b0060dc0083300a0bc0082b00a09c0082302207c0081b02205c00813006d3c01b4b006d2801b47016d1801b4300e93c03a4b00e91c03a430068fc01a3b0068dc01a3300a53c0294b00a51c029430064fc0193b0064dc0193300a4bc0292b00a49c0292301613c0084b01612805847016118008430060fc0083b0060dc0083300e0bc0082b00e09c0082300a07c0081b00a05c0081300717c01c5b00716801c5701715801c53006d7c04b5e006d6c01b5a006d5c05b56006d4c01b52006d3c01b4e006d3402a5f00a96c02a5700a94c01a4b00692802a4900691c01a4600690c01a410068dc01a3600a8d40595f01656c0595701654c0194f00652c0194700650c0193f0064f40193b0064ea191398604e0019370064d80393585c4d0019330064c40292f00a4ac0292700a48c0585f00216c0585a01615c0585600214c0184f00212c0184700210c0183f0060f40083b0020e40183701a0d4008330020c40282f0020ac0282700208c0881f00206c0881700204c02b6c834d8002a6c0169a002a6401298004a5c81495002a4402215004b5e016d7608355012d4802b4600ad1402a5600a95401a4e01693405a4500690804a3d0068e801a360128d401a3400e4f4039350164a5381210161680585601a0b40582500e8f003a3401e4d004a4e01290802a3600a8d61113d8404d40392d01e4940584a01611802c5e01717401b59006d4402a5e84c97404a4e01290802a3600a8d40295e00a564029528485460f15000e4b40392501a17402855016128058460028d005b6c818d9002b540169520d24c0128f000a3400ad3402b4501695a0625501691805a450168fa0b23d00e4b60a12900e495211210161680585601a0b40082901a0940082100ad1001b6800ad92083580129b20625801694002a4400297000c500065300293481917805c5d00ad7401b5900ad5401b51016d360534500a97401a5900a95401a5101692405a4100a8f402a3500e575eb15900e5560415101a1740085901a15400851016128058465b89518a24c3d48f20113800e4d000828022091fc1240020a1502408048f11b23000a5200194000e4d002a5c 17 131071 7 127 11 2047 22 4194303
def cc_28_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf555a2b2a55927578c0f40ca9b5a2b34f59802986922548f043bd79d80cea04750039031c408e200708138401c004d90e6b8235c014ec054a6152a00940040002000002 0x1b4f006d2c01b47006d0c04a4f01292c04a4701290c01a3f0068ec01a370068cc0494f01252c0494701250c0193f0064ec019370064cc0592f0164ac0592701648c0484f00212c0484a01211c0484600210c0183f0020ec018370020cc0582f0020ac0582700208c0781f00206c0781700204c01b4f006d2c01b4a006d1c04b46006d0c03a4f00e92c03a4700e90c01a3f0068ec01a370068cc0494f01252c0494701250c0193f0064ec019370064cc0392f00e4ac0392700e48c0484f00212c0484a01211c0484600210c0183f0020ec018370020cc0382f0020ac0382700208c0581f00206c0581700204c01b4f006d3401b4b006d1c01b45006d0c04a4f00292c00a4a01291c00a4601290c01a3f0028ec01a370068cc0494f01252c0494701250c0193f0064ec019370064cc0592f0164ac0592701648c0484f01212c0484701210c0183f0060ec018370060cc0682f01a0ac0682701a08c0581f01606c0581701604c01c5f00717401c5b00716801c5701315801c55006d7c04b5e006d7401b4f006d3801b4d01297c04a5b01295c04a5300693c01a4b00691c01a430068fc01a3d0068ec01a3a0168e6402380068dc01a3600a8d63f2340068cc01a3101257c0495b01255c0495300653c0194b00651c019430064fc0193d0064ec0193a01e4e63e1380064dc0193600e4d63d1340064cc019310164bc0592b01649c0592301217c0085b012168048570121580085300613c0084b00611c008430060fc0183d0020ec0183a0020e4008380060dc0183601a0d63c0340020cc008310160bc0082b01609c0082301e07c0081b01e05c0081300717404c5900715404c5100ad7802b5d012d3804b4200a97401a5900a95401a5101292802a4600a8f402a3500e5740795900e5540795101e4f40793500a4a40792101a1740085901a1540085101212804846012d3c00b4b002d2804b47002d1804b4301293c04a4b01291c04a4301a8fc06a3b01a8dc06a3300a53c0294b00a51c0294300a4fc0293b00a4dc0093300a4bc0292b00a49c0292301213c0484b01211c0484301a0fc0683b01a0dc0683301e0bc0782b01e09c0782300a07c0281b00a05c0281300b17c04c5e00b17404b5f012d6c04b57012d4c02b4f00ad3402b4b006d2402b478e8d1402b43006d0402a5b01296802a5900a95c02a5600a94c02a5100a91c02a4600a91402a3f00a8ec02a3700a8cc0495f01256c0495701254c0294f00a5340294b01e5240294700e5140294300a5040793f01e4ec0793701e4cc0292f00a4ac0292900a49c0292301e4840485f00216c0485a01215c0485600214c0284f00a1340084b00a128008490021200284700a118068458e4110008430021049f03f0020ec630370020cc0282f0020ac0282700208c0781f00206c0781700204c04c5f01716c05c5701314c02b5f012d7802b5d00ad5c02b55012d4c04b5200ad3c05b4b850d2802b47016d1805b4300a95c02a5600a95405a4f00693805a4b82492805a4701691805a4300690804a3f0128f804a3d01257c0595b01655c0495301e53db614b01e51d821430164fc0793d00a4ec029370164d4059330164bc0392d0164ac0592901649c0392501648d3512101217c0085b016168058570161580085327813c0084b18811c008430160fc0083b00a0dc008330160bc0682d0020ac0082901609c0582500208c0082104c07c0081b01e05c0081300717805c5a01715801c52016d6805b5600ad1802b4500a93401a4900a91401a4100a8f402a3500e5363614900e515b31410161680585601a1340084901a114008410020e40083100ed3c03b4b00ed1c03b4300e93c03a4b00e91c03a430128fc05a3b0168dc04a3300a53c0294b00a51c0294300a4fc0293b00a4dc0293300a4bc0292b00a49c0292300e13c0084b00e11c008430120fc0083b0160e8058370160d8008332700bc0082b18009c0082300a07c0081b00a05c0081300a5018113001a1300084000ad7804b52848d2802b4601297805a5a01695804a5201e939b524a01e9198024200a8f803a3d01e8f002a3a00a8d802a3500a8d002a3200e5780595a01655803952006539b314a8cc5180194200a4f80393d00a4e80293600a4d40293400a4c80292e00a4b40585a0161581202d0020a4078250020840681d002064068150020461124801e8e002a3466c4f00293400e92002a448408e22d1308bc130008408b05122a0148b04d22a1348b49100495c8ac5517913c00a4d0008188a40500a13c00a4d004b4f016d2c05b47012d0c02a4f00a93802a4b00a91c02a4301290802a3f00a8ee0f23a00a8dc02a3600a8cc0494f01652c0594701250e3113f8c04ee2e1378a04cc0292f01e4b40292b00a49c0292500a48c0484f00212c0584a01611c0584600210c9b03f0020ec5f0370020cc0282f0020ac0282700208e2701f00206e2601700204c02c5f00b17805c5d00ad7e3535d00ad6c01b5900ad5c02b5500ad4c01b51012d3c05b4b016d1c04b4300a97c02a5e00a97402a4f00a93802a4b00a92402a4301290802a4100a8fc02a3b8388e802a3700a8d802a3300a57c0295e00e5763415c00a56c0295900a55c0295500a54c029528c85462515001253c0594b01651c0494301e4fdb213b01e4dd7e13300a4bc0792d00a4ac0292700a4940292300a17c0685d00216c0085900a15c0285500214c0085101213c0084b01612805847016118008432680fc0083b1780dc0083300a0bc0082b00a09c0082304007c0081b01e05c00813006d3c01b4b006d1c01b4300a93c04a4b00a91c04a430068fc01a3b0068dc01a3301253c0494b01251c049430064fc0193b0064dc019330164bc0292b00a49c0592301213c0084b01212804847012118008430060fc0083b0060dc008330160bc0082b00a09c0082301e07c0081b01e05c0081300b17801c5a00715802c52012d7804b5a012d5804b52012d3804b4d01296804a5600693405a4900691405a4100a8f405a3900a8d405a3100e5340794900e5140794101e4f40793901e4d4079310164a4079210121680485601a1340084901a114008412640f4008391700d40083100a93220240 17 131071 7 127 11 2047 22 4194303
def cc_28_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x408a9b2a4ca9d65402e8857400a9a141279fc18f70e7b8035909a018c90e64802a108ad482c54002c 0x6d3c00b4b002d2804b47002d1804b4301293c01a4b01291c01a4301a8fc01a3b01a8dc00a3301253c0494b01251c049430164fc0593b0164dc059330064bc0592b01649c0192301213c0484b01211c0484301a0fc0683b01a0dc068330060bc0782b01e09c0182301607c0581b01605c0581300717c01c5e00717401b5b012d6801b59012d5c04b56006d4c01b51012d1c04b4693cd1404a5f01296c04a5701294c04a4f00a93404a4b01692404a4700a91404a4301290401a3f0168ec05a370068cc0495f01256c0495701254c0494f00e5340494b01e5240494700e514049430125040193f01e4ec079370064cc0592f0164ac0592701648c0485f0121740085b01216804857012158088553281500085301213c0484d00212c0484a0021240084801211c0484601a1165104400210c008410060fc0083b0220dc008330160bc0082b01609c0082301e07c0081b01e05c0081300717801c5d012d7801b5d012d3801b49006d0801b4100a97405a5900a95405a510068f405a3500e5740795900e554079510064f40793501a1740085901a154008510121340484a0121180884502211005b5a016d5801b4e006d3402b45006d0802a5e01696805a5600a94801a4e00693401a4c00692801a4600a91401a420068f801a3d0164e55b13100e4b64e12900e49559121016168058560220f40583501a0b40082901a0940082101e96807a5600693801a4d00e91401a4201e8f95a23200e5780795a01e558039520065380194d0065300194a0065180394500650a4c13e00a4e8029365644c80192e0064b40785a01e1580882d01e0940681d0020640681500204401c5f01317801c5d00715c01c5500714c01c52006d5e4f356006d5401b4f006d3801b4d01297c05a5b01695c04a5300693c01a4d00692c01a4701691401a430068fc01a3d0068ee4d2390068dc02a350068cc01a3101257c0795b01e55c0495300653c0194d00652c0194701e514019430064fc0193d0064ee4b1390064dc039350064cc0193101e4bc0592b01649d5712301217c0085b3a0168088570221580085300613c0084b00611c008430060fc0183d0020ec008390060dc068350020cc008310220bc0082b01609c0082302207c0081b01e05c00813016db20b36000a99205254016910c805482cda005b64016d1002a6c00693004a4431c15005b5a016d5802b4d834d2805b4600ad1402a5e00696801a5600a94801a4e00a93404a4a01291805a4501291001a420168fa0b23d0164e55613100e4b64712900e49553121016168058560020e40083101a0b40082901a0940082101e9b1a526000e591a015401e510c60546949a007a6401e9100396c0065300494431415007a5a01e95803a4d6a092807a4600e91407a3e5548c80395e0065680195600e5480194e00e5340494a012518079450125100194290c4f80293a00a4d95313201e4b9a512d01e168078560020a40082101a0740081901a0540081100717c01c5e00717404b5f012d7804b5d012d3c04b4e006d2c01b49006d0c04b42006d0405a5f00a9764925b82496405a5700a9564825391894404a4f01692c05a4701290c01a3f0168f61523b0168dc05a350068cc0795f00e5764515b6905640795700e556441539085440494f01e52c0794701250c0193f01e4f5b713b01e4dc079350064cc0792f0164ac0592754848c0885f01a1740085b0021640885701a154008530021440484f0221340084b39c1280884732411808845310110008430060fc0083b0220dc008330220bc0082b01609c0082302207c0081b01e05c00813006d3c01b4b006d1c01b4301293c04a4b01291c04a430068fc01a3b0068dc01a3301253c0494b01251c049430064fc0193b0064dc019330164bc0592b01649c0592301213c0084b01212804847012118008430060fc0083b0060dc008330160bc0082b01609c0082301e07c0081b01e05c00813006d3c01b4b006d2801b47012d1801b4300a93c02a4b00a91c02a430068fc01a3b0068dc01a3301253c0494b01251c049430064fc0193b0064dc0193300a4bc0292b00a49c0292301213c0084b01212804847012118008430060fc0083b0060dc0083300a0bc0082b00a09c0082301e07c0081b01e05c00813 17 131071 7 127 11 2047 22 4194303
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_18 (Nat.sub p 576)) (cc_28_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_28_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_28_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_28_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_28_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_28_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_28_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_28_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_28_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_28_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_28_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x25108800b4f92dab49c4a64b4732613e92c9c802d2e424b72125391c94c84946422b72115390c9f4845440168f1e2388f11a4784e23c2691e034005a1c72d163908800a4f00525c6c526256bb1295c8cca344a5462627f1313b8bc2644c4de29489161348a4aa4544d229029131338980fc4c05e252a000a4786d2643691a1f07f1024087c1bc369121b2510d92486c1200290e172730b93885c9a0028fdfa8aefd35a83d2ec1e5461027b0813583ca83f4d5a0d498fd25b8291ec144a5fa4b5043587e92bc0917a0468b021517e92b3f44be01478fd12b7fcab3f44a5fa24efe12c7ed1a3f448c01476fb9417dc260028ddf52a2f8a567c51f3e4559f125200a337b9a2bdc1100129ef5a387ac9c3ced2de8470f413879da180252de5492e3b5d71d2e3c4919c74a2eaa3f7551dbbc131d546eec34476d1a3b0951d9468ec02475519baa0bdd504ee3a5073db039e9b1cf4c0e825073c9438e8edcd688e436072136390951c94a0e412871d1980251dbd298de9467041fb84501c106ede9446f49e37a4d1bd028009436e51cb728e1b94680093f6362bb1ad6db34c0d996c6ccb031ad5d8d696c6b476352d354945ac47ad62356a9283545758d4acd413c634adb4a4f9a525ac695a68d2c31a55d9f8bccfb4567d28b1a5598d27ecb35a66ca832cd5996694cb3466592d32c9598d27cc9a4c64c9e31a4ed8d26ec813c6392231c4f18d2660093b61120b12d4189250c223b6192030c5418446ec204c0049bae8d6d81488bfa605fcb62e8d5d7c4a2be2455d0ab2ecd69792a0bb3565d92d2ec9597427cba12e00499ae44a16a696b81285a9a1ada8e56d462b52465ac92ad45280125eb413657da52cc5315f496b214c57d21ac24e561262af94657c970024ad5d69400927561a42b092158290ac1443ae2daa6d81534c0a996c54cb01d715ceb696a7a3a53d1b1d6d294d29a75b4652da61d6d0ceb496a2b4a515a328a8f54546a75a4a5051d2828d94129a75a464fd1e1d690d3b4749e2364ec969d68d0eb2b69b34a4d92526c518eb2b4759574be2f25ed752f68a97a3a4bc9d1d6559296b094a584a9242548e1294687594f49c9e246d11234b89194c48c9e1d652d1b2b48d95646ca32364f91b27a8d92e46c969d65291369089a484592422c8e1134688a12444c2e1d651d028b481456409ad21a9410d2a081356409a72144a1024728123141c9e2044e5022628104e40c2a204108eb28c8013c3c5a21fa8d0fd29878a543e51a1f4490f9288789643c4a61e24f0f1258792343cc921e4510f1028759433bc9e1dcd10eb03e763443ac0b80248c0109e6c34b361a39cc4a4d847672129361199c44f8d82767013e360999b4d28da4946d14a36c261b4518d82466c046004251ac4a4cc4a26a13e330a899ad80cd4c06696c33ca219a580cd2a8661230042394a8f4a546e6294b314a198a12cc508652a3530c0c94a50cc10325292b2fc1714a10cbd05c5282b2ec2e14cd14a64a45323a298a914c4e8a60bc5a0342982914c114ad49a569322b49515a0c8ad054530442ac2214c0e8a76a053b4429d2214c0d8a502600846289289445446b6ac503541ad2f8d696c9b6d84d96c26cb00d695c964a84b2442589412c4906b4a647b5a24ca811ed588f4b447a5623c948d68e48d6a83595f1acad910db0884d8442601acab906550832884193c20c9a0d654c7c4b4402501f12b0f85687c2ac3e13e1ac9c8f2910792903592f1d9a40ec5106b2563a3481ac938d8d206c490382381b11a0d85506c290361441ac918020fc692503323919c9e0cc4e4288b4324580a12f85096c5f8c02f96c17cb005095c5a4b82d244168940b4490284a628b5e159a20ac4d0516a428a5a14ca80a2958512521424113e2c05057c282b62546012936094980282ae2295c114a208a4f045268141530f12f082910414681e2520f0ad07c9403c2ac1e13e0a0a0872d40394b81412f0d92806c57028256193500c9280645402824e14a340bc920525702b468161240acaa05254029288141230041b84c544174ac0b95b089b00449b0172ae0b93f05c998309681d4a00c2560611f0308c8182b40c15605c948020bc1526200827011ad822980112d8023570111d8088cc0d4a202156015ad014540056ac02a5a0152b00a4e4052620213e0040f8048c80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 594 bds_28 (dagTraceF m_28 s_28 8 f_28) (cur_28 0) s_28 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 224 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 224 256 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_8 : treeBlockF 256 288 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_9 : treeBlockF 288 320 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_10 : treeBlockF 320 352 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_11 : treeBlockF 352 384 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_12 : treeBlockF 384 416 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_13 : treeBlockF 416 448 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_14 : treeBlockF 448 480 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_15 : treeBlockF 480 512 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_16 : treeBlockF 512 544 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_17 : treeBlockF 544 576 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_18 : treeBlockF 576 594 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nj_28_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_7 (fun _ h1 h2 => treeBlockF_at nb_28_8 h1 h2)
theorem nj_28_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_8 (fun _ h1 h2 => treeBlockF_at nb_28_9 h1 h2)
theorem nj_28_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_9 (fun _ h1 h2 => treeBlockF_at nb_28_10 h1 h2)
theorem nj_28_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_10 (fun _ h1 h2 => treeBlockF_at nb_28_11 h1 h2)
theorem nj_28_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_11 (fun _ h1 h2 => treeBlockF_at nb_28_12 h1 h2)
theorem nj_28_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_12 (fun _ h1 h2 => treeBlockF_at nb_28_13 h1 h2)
theorem nj_28_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_13 (fun _ h1 h2 => treeBlockF_at nb_28_14 h1 h2)
theorem nj_28_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_14 (fun _ h1 h2 => treeBlockF_at nb_28_15 h1 h2)
theorem nj_28_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_15 (fun _ h1 h2 => treeBlockF_at nb_28_16 h1 h2)
theorem nj_28_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_16 (fun _ h1 h2 => treeBlockF_at nb_28_17 h1 h2)
theorem nj_28_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_17 (fun _ h1 h2 => treeBlockF_at nb_28_18 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := nj_28_18
theorem lb_28 : LowerBin m_28 s_28 g_28 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f0
def s_29 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_29 : Nat := 0x10707070107070f0
def ep_29 : Nat := 0x8000006000000060800060000000600080000000000000000010202020102020001040404010404000
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f0 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 7, g_21)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_21
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_30 : Nat := 0x77007f007f00ff
def ep_30 : Nat := 0x8008000000008000000800000000000000000000000080008000000220020002000000044004000400000
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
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
def g_31 : Nat := 0x170077001f007f00
def ep_31 : Nat := 0x800080000006000000060000000000000000000060000000e00080012002200100020001400440010004000
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff00 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_23, s_23, 5, g_23), (m_4, s_4, 4, g_4), (m_24, s_24, 5, g_24)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_23
  · exact lb_4
  · exact lb_24
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x861410a080f057413a01c82e40700b11c0e0001 0x38481844383818346340815c095038581854523431345344334464542a3842340938213438381834a34f934b734713432a4f2a4b2a472a432a3f2a3b2a372a33094f094b09470943093f093b09370933092f092b092a092729260923184f184b384a184718461843183f183b383a183718361833182f182e182b182718232822081f081b08170813001f 13 8191 6 63 11 2047 16 65535
def f_31 : Nat → Nat × Nat := unpackForestF 0x2d3c5a5c15c168e51515a21234368844d05a1801f 4 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 11 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 11 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 11 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 11 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000ffff
def s_32 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_32 : Nat := 0x777f00007fff
def ep_32 : Nat := 0x88000000000000000000000000800000080000000080000080000002220000020000000444000004000
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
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
def g_33 : Nat := 0x177700001f7f0000
def ep_33 : Nat := 0x808000000000000000000000060000000600000060000000e08000012220000102000001444000010400000
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff0000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_25, s_25, 5, g_25), (m_6, s_6, 4, g_6), (m_26, s_26, 5, g_26)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_25
  · exact lb_6
  · exact lb_26
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x861410a080f057413a01c82e40700b11c0e0001 0x38481844383818346340815c095038581854523431345344334464542a3842340938213438381834a34f934b734713432a4f2a4b2a472a432a3f2a3b2a372a33094f094b09470943093f093b09370933092f092b092a092729260923184f184b384a184718461843183f183b383a183718361833182f182e182b182718232822081f081b08170813001f 13 8191 6 63 11 2047 16 65535
def f_33 : Nat → Nat × Nat := unpackForestF 0x2d3c5a5c15c168e51515a21234368844d05a1801f 4 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 11 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 11 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 11 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 11 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff00000000
def s_34 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_34 : Nat := 0x1777777f00000000
def ep_34 : Nat := 0x6008000000000060000800000000060000080000000012222220000000001444444000000000
theorem epk_34 : ep_34 = edgePack 0xffffffff00000000 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_20, s_20, 6, g_20), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_26, s_26, 5, g_26), (m_8, s_8, 4, g_8), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_20
  · exact lb_22
  · exact lb_24
  · exact lb_26
  · exact lb_8
  · exact lb_5
  · exact lb_7
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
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

def m_35 : Nat := 0xf0f00f0ff0f00f0f
def s_35 : List Nat := [0x5050050550500505, 0x3030030330300303, 0xf0f00000f0f, 0xf0000f00f0000f, 0xf0f00f0f]
def g_35 : Nat := 0x1070070f10700f0f
def ep_35 : Nat := 0x80000000000000000000060000800600000000000000000000010200200102000001040040010400000
theorem epk_35 : ep_35 = edgePack 0xf0f00f0ff0f00f0f g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_7
theorem sub_35 : ∀ b ∈ bds_35, 0xf0f00f0ff0f00f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c066829a02680990664098064c593024c0920640290024008f063c08e0624589022408806182860218085061408405fc56760c7601c0001 0xea300364900c8240368d00ca3403ad100e1280344900042803009009930022490078140224d0079340269100913c0204d00041801c0500492000e4d00281400e490029240128d00414c00c510004180080501023f03e8ec0f23702e8cc0b13f02a4ec0a13701a4cc0612f0164ac0512700648c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104c5eb4f176d2c5d347160d0c5724f15892c55a4714290c4fa3f13a8ec4e2371248cc0054f00152c0054700150c0053f0014ec005370014cc0052f0014ac0052700148c0044f0011340044b00112800447106118004450cc110004430010fc0043d0010ec0043a0010dc2a0360010d41b0340010cc0042f0010b40042b0010a800427042098004250040900042300107c0041e00107616b4f846d2e0cb4778cd0ddf24f76892dd22476a290da223f6668ed8b2375708cd5794f00152d4e94700150d4713f0014ed3a1370014cd2f92f0014ad1e92700148c0044f00312d0384a00111cea84600310c0043f0030eccf83a0010dcb68360030cc0042f0030ac9b82a00109c8282600308c0041f17e0780041b00105c004130020480001f 14 16383 6 63 10 1023 22 4194303
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809619229209209018e18455585215014e14c14a14a04a04624604604413a5381380380342340340321285014000000 0x78481d1340a051d1240a491e23476531c94401061c014a68fe923ba28de5233924fe413b8e4de01337e4bdf12b7a49db923010fc043b010dc0433010bc042b0109c04230107c041b0105c0413014917130014913120014e161241e05161345c911693c564d004181c0500528484d028144849132344a53119440106020146a929a246668e9923662539814a5e5195142524f9413a4e4d91132014b8052d010a40421010740419010540411 12 4095 5 31 10 1023 18 262143
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81a8702de1bc1706e05c0b434154a28050098511220440805001e128a500a01211c4380700c118028402800 0xbc8d30344be4a2e924010a25824018d0053c484913234ae532b14401061c014cad2b2346c693b124ac291ae242018f8063db64f59135b44b6c929b0496a921010e40431010b40429010940421a08c27124980927234988d283449e4a26924010a258248c4c22124840522134844d232448a4f21934010620814 11 2047 5 31 10 1023 18 262143
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c0370ec1c4b88310601b85702e05a1b03396704e098320a404808c318220ba51702043084108010001000 0x7d468988d1fda23f1287c248010a1ec123b130742481e051d09a0793476488ea4f1cc9a0041872028da481ac9a348146b248d2491b51a3614c6a28801061a00a4123f81477008dde919bc93f78276ee4ddc499b812f6f256dc49d9c918043f00876010dc02198042f008560109c02118041f008360105c02098063460460018e1789226024 11 2047 5 31 10 1023 19 524287
def cc_35_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa1a059468a58a08438027847426c46a16244ea4c14c04a14a04a04813e53c13c03a13a03a03812e5074060060041002 0x2923785459088500d002144f0249b460dc150022419044580684e09261224b1246d0884c0d250124d044570684a091ac1a1202498468d4111581a11824690680a092591a340443806808091ac9a4a2346a288014d002924db44994b92e95002944a924670a8aa110881a004289304801d1003262f234606891a4a23092004287b04801d1002a6161342e4890c4f2149a004187202801d3803a6c8a4d6448b208f63d1cc72358b46314534d0a2c493d882730e4d610988044900882010f4021c8043500862fe8c1f49226024 12 4095 5 31 10 1023 19 524287
def cc_35_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xde3a9748e45bcd656c8563a85412714a4923151dd3a16aad057aa9648a901099f2368648aa1412081a828805 0xb449005400848be044630342002400a348f0546204400838bc0341f024b934000858640548e044610341e024b6234b413460044b20341d0248d0445f034b80245e0341b024b63448c0445d0341a0244c03419014b43447b0444b034180141b124b234400a4400a341a124b9454b7238b523400938b31348b0545c04400838b10341702400b448905400848af04449034310240092488054480443003400828ad024aa240008583405487044470342f024a7234a51242e04446034a302486044a90342d0242c03444024a724485044430342b0240f03442024a524472044410340e02444124a3244009444313400924aa354a824ca624400928a412484054400442a03400828a202400a34700545a04400838a003429024 11 2047 4 15 11 2047 20 1048575
def cc_35_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40e203083687b405a02d01680b405a0261d3009804b065812c09604b02580f4e7a03d01e02f007803b05d80ec07603b0169c02d 0x6fa346ea3471b447125c70254005286f124004286e0240074e0074d6d24d68a456ca3d6c2356b94d641456b13d6a935004490044100439004316914c69b4a68b466824a67a460063e0063d6713d629356692d661250043900431004290042164a4c633486524a6424663a3a62a366214a619466113a609360052e0052d0042900421004190041181b4f80b4b803477bb437aa4f79a4b7924774a4373a3f72a3b722376da330054f0054b00547005430053f0053b00537005330052f0052b00527005230044f0044b0044a004476a046004430043f0043b0043a0043765836004330042f0042b0042a0042760026004230041f0041e0041d 13 8191 6 63 10 1023 20 1048575
def cc_35_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc46230380bcde2e33f9c48e410b72b2d90c860b0172b8589fcf0633012c4a0b040200200 0xfd344fb344f9344ff454fe238fc23400938fa13400838f8034d605400848f6044c403400828f4024f124000858c8054d5044c3024ef234ed124eb024ef244ed244eb244f1354f024cee24400928ec12400828ea024cd04400838e8034c203400828e6024e323000848c5044cc034c1024e1244df124dd024e1234 9 511 3 7 11 2047 20 1048575
def cc_35_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0dd02c895c2ae05702b03580ac0550678d3c0981cc025832c08e2450a281140880c4022010c17a30ebc7002c3160080c18a003 0x8f93c00e58006548ea488d9408c9348b0148c9448b1448da548d14c8c1448b93c004188a81489a4800e38006348893c00e480064487a38869308594484014859348413486a448615c851548493c00418838149ab4f99b4b97b4793b430064f0064b92a4a0064700646006430063f0063b9123a0063700636006339014f8f14b8e1478a1438913f8813b87137831330052f0052e00d2d0044f0044b00447004430043f0043b00437004330042f0042b004290042700423004210041f0041d0041b0041700415004136c85400448820446804400438810347fb4000458688546c044678347ea347d9347c834 13 8191 6 63 10 1023 20 1048575
def cc_35_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20f103803b43da06d02f9ccad6403009800b825a0ad016029c54a12501280940480a40118270738010307823c00660300006000 0x27e4693d234a01a24f8492780494334aa11a350493a7648401a3e00d1e8024f40126b3a12d9c8928020e4010620182d00c12dacd3ed269768347b01a1d7c93ebc4975d247ab121d548fea847753237a611980653c0129601947004a18064fc0127601937004998064bc01256019270049180613c030960184a00c23d10118030860183f00c1d8060e80306f3803600c1980209c0104c008250040f80207803036018170040980204a6c49000a449a11c0028d00329131014971a0490960014a93215c980a84ac4d2520692b344949a24b91525a47000a349609c4a84d0010712803490926c749140128c009459209d4984d8032540192600416802094010320081100c9244c8f61e46b2414a918a30024d80126a0192a00c930020b40104a0081900408c849600349000a44 13 8191 6 63 11 2047 21 2097151
def cc_35_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8764d0b40d0331cc321b1a93a064488a2088211842016999160571585334c130178410c42100800 0x8b824ae24000c5800454a2844ad234ac124ad244ac244ae354ada4caca4400528ab9248f8249d04400c380043484824a923000c48004449c834a8244a7124a8234a7234a9344a8a5ca7a5400528a69248882400f4400e4c9fa349ea34a0344a4924a402400f4e00f4da5a4da1245a5239a3a310054d00545a313da2935004490044100c3d00c3500e34a023000e389f9249e824 10 1023 4 15 10 1023 20 1048575
def cc_35_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xda0ed03099840c00e002e87740b22570ab815c0ac0d602b015419e320bd0007433a01a0cb8650328013048063c11818c00192003 0x34697e24abe9230068e80346d7913abb89b0024980124a0083d0041a8020a4010437b24cbc9260065300128801b48005a25dc4f2ea24173144b800a5cc492e024975234ba0ae5c8552e229800818b780a002d3c016979d34a005a3802d18016879b24fcc925e5c91f1e48600a3f0051f0068f71a29f8b14bc38a3dfc50c0127f7c13d0049d8024dc0126a00933bd097de04aeec24f6e1230042780212c0108e008430041f8020ec0107200837004198020c40105e0082d0041580209c0104a008230040f80206c0102e0081300c245b0112820694a05400c1c5a80d2ce68001858a102a5948d2c6269400449f81a594d12920893e0349e81a58cd12900893c034b3a2a5988e2c846800938b109a51c1527608801838b081a5181500309000844 13 8191 6 63 11 2047 21 2097151
def cc_35_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd028ca02539424190204789e0781e0745d070566581425012244510404b52489024090204801c407 0xce34dcc345006460064500e3a00e36bf12dcf1250043d004350042900421ce35800f4800744cd24c00f5800754cc348cb240c9924c8824c9a44c8a44cb354caa4cca128c912400428c8024c734800744c614c0054400e38c4824bf35800754c525cc4250c3140c1924c0814c1944c0944c3254c294c00544c213cc113400418c0014 10 1023 4 15 10 1023 20 1048575
def cc_35_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd84eb07407904c416203101841c206006d0d680b405906c035c1ac0d30e29d101860c2060050007e0bf01f02ec37603b0169c02d 0xe2b54e224ce124400528e0124d6854d183400c28df824b8834d103400c2800424dd23000c4800444d0824dc244db124dc234db234dd344dca5cdba5400528da924bd82400f4400d4cd3934d2934d4244d7934d701400f4e00f4d0064d00645d9a3dd9235d894dd5145d8139d6931004490044100c3d00c3500d24d413000d38d3924d2814d3934d2934d4244d3134d2014d5a4ad52460063a00636d494ed1942d113ad093600d2e00d2d004290042100c1d00c15ea34fe9b4be9347e5b43e4a4fe3a4be3247df243dea3fde23bdda37da23300d4f0054b00d470054300d3f0053b00d370053300d2f0052b00d270052300c4f00c4b00c4a00c47d604600c4300437004360043500c2f00c2b00c2a00c27d002600c230041f0041e00c1b00c170041300412 13 8191 6 63 10 1023 20 1048575
def cc_35_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02de0af01780bc05d06e81701aa3a6bd1868813c21c08e007003609b00d02506280110c880383161880c4001c10818304006000 0x1e235c002d51e134877cd01dd1207684d1d8014768491d81247748d1dc15c002551db14c7645100081875c05000b4f002d3801b4d00293e0524d00292c00a4700291400a4380c8fe0123b7fc8ddf723300253df514d00252c00947002514009437cc4fdf113b7bc4dde71337944bde312b77849dd612300213c0084b0021240084700210c008410020fc0083d0020ec008370020d4008330020bc0082b00209c0082300207c0081b00205c008136cc1500184800211195034744d0001858002151b204473c8d1cd13473cd11cd344745151d02387388d0009387304d19a034006121ca0446a4091b00540060a1c8024714900018586a8151c3234704491a804469c0d1c32446bc111a60246940d1c12446b8111a4024 13 8191 6 63 11 2047 22 4194303
def cc_35_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4ad0b42d0b06c0ac6569419c6418160153541143c8f03c0f0384e0344761c052140320841104001 0x7ec493f2049fb234fc91a7f8d13fa4b9fc128fd0920020a3f004801b4a00da37888f7ec46bf214af80a30024d80126a0084d004228020e401063f435cf912e006570012a801c580062a7c0533dc261eb124f480a7ac4d3d2269ee244f68ae7b04f3d426800818f400a798970014a9e415c004aa006d1003499e0024 10 1023 4 15 11 2047 21 2097151
def cc_35_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xee1f703713b80dc06d07603ac1d40e70ec9d601ae0d702b81581a8154029834c0a40cf0e09c52d28008304001c10e0040c200004 0x87c8d21603482809223344888972202540024a21e124854112090340060a21d0240068d00193c8344920b1248388d21714485805000b4a002d1a1b24a86891801a3e0068f61913d8484d618129854484008390020c40182d00609401924838480019288344d20b0148344920b1248388d20c14482805000a4a00291a1323a8488da1114a84051a0f13e8244c80192e0064b4008290020840181d0060563c34f8ecd2e3a3478ccd0e3224f8c492e302478a490e2723f8948ee242378708cc0194f00252c0194700250c0193f0024ec019370024cc0192f0024ac0192700248c00847002118008450060fc0183b0060e8018378500d8018330060bc0182b0060a8018278200980182300207c0081e00606c0181700204c00812006d2801b4680892a002460028d800a357884f606135002134008450020e400831810d720235c00697000a5400716000c54800931fe230 13 8191 6 63 11 2047 22 4194303
def cc_35_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0135ada02c435a22b09580ac0540aa014828c64409f0cd886423201900c026002e091188803831c00b0c4061430a00404086001 0x24f000824978d7a5d35a968d5a57352958d3a5534a948d1a4f34293896a4b25692892a472460028f800a3d00256a4315600252a3f1468f84f80093d8f84b8009290024880092100616800856006128008460020f80083d0020f0008390020d4018320020c4018300020b40182a002098008250020900081e002049fd04486c110018380020d239340006160008548680d2372348d44d2373448d4d12394548e08e2362340024e2341348100d1ed0448440d0018280020922f240006160008548400922d2348ac4922d2448ac9122f3548b89322c2440024a22a1247d0090018388a00d20f0248601100182889809223230006122120448849121f1248380d20d0248848d2170348300920b024 13 8191 6 63 11 2047 22 4194303
def cc_35_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe970b81c0d26833367a950a81409248232e76cb6194ac50a812474349a0b43c188c04404 0x6120008440020b001820970d725b350002170018509349124c354964932582440028d2461240060a0008240060e0008340020b00182095116253450002130018409248d248344944972502540028d2421240060a0008240020924d23491449000a50930902441440021500082492491241124002902482309004d0008449149124513000211246250910510008440020524123490448000834908902401340020d000814 9 511 3 7 11 2047 22 4194303
def cc_35_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a1e24189021c2831208182020027c11e824fad3424b09242470910342090023e08f803e00f413718d033208c022e08b802e00b412718027 0x27b344a009727f254002912421240060a0008240020d27c24490449000b409ec8c240124002112783449e08c0008449e4d42772440021100082400293000834a3517a8c45aa2515a86452a14d6a82356002d3800b4da04936662499489167e2419f48f67a23500256a761569d45380094d9d44f8009390024c8009310024aa3f126006168008560021380084d0021300084900211401842002104018400020f40183a0020d8008350020d00182a0020980081e00204800a340020926c24000215000a340020926423000211000a48006120008440060a000824006160008549a88d2451249a89126c3549ac932692449184900182800209000a380060e0008340060a00082400612000844988912411249888d26434498c97261254908490018280020927335a9c8d5a7134a9c0d1a6f25e9b896a6d2569a094a6724e99892a6524698090800a3e0028f40093a0024e63e1360024c63e1260024940185a0021580184a0021180083d0060e8008360020d4008340020b40182a0020a401828002098008250020900082100207800812 14 16383 6 63 11 2047 22 4194303
def cc_35_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x89097ab5c09682570d5425309442510144050052864809182430d0421a9c6021608580160048412004410a1c24109001c203100420100001 0xb5c00211000c5e003176ae35da64d6689355aacd46aa34da9cd16a625d9b89665a255a8c946a224da7c9169e15e0025769e14e002524009420025040093a9d84d80092a90c4980085e0021740085c00216400855006148008510061400084d00612800846002114008440060e8008360060a80082600207800812002d1000834a5cd0000854002d2001848002110018380020d001858002152952349e04d295344a5d15296238a508d2791340060e000834002d10008349908c00084400293001828002090018480021129c45aa6d15a9a35ea64d6a98356a4cd4800b4e002d369224da449165623da408e68f2359808c40094a00252675146002506751360024d40185a0021580084d00612800846002114008440020f40183a0020e4018380020d8008350020d0008310060a80082600207800812006120008440020f001830a2c9728a25000217001850a10d1283454002d1288238a1c8d2791340060e0008340020d2842349e04d000b50a0cd02771440021500083c0060c27c234 14 16383 6 63 11 2047 22 4194303
def cc_35_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c023008b062c08a061065ba5642570950352094024e092c349088a720088001f0460717045c015084440f083c00e041c706041800408004 0xaf48d2bb234afcd12be15caf05500192c002062ba014ba0d36e334ac50d1b12345c28d130925ec1c9770425cbfc96afd256bec956f0254bac94aea24eba0936e723eb8c8f66012db784a8009290024a2d8126b58496c71240024861c05a758159b404a5b81194c03a4180d80082db000a8018290060a2b902600209400824006084db01e24804800c540021129734000215000b5c0060e00083400616000854003150008449b090000854002970018280020900185800215000c5e003176b735dad8d568d34dad4d26b4345a4cd06b325dac89565e24dac4926b02459a09040095a0025669e1560025469e1460025140085d00616800856002154008540021340184a0021240184800211800845002110008410060e8008360060a8008260020780081200213001840aa4d12a8454002d52ad238ab08d2791340060e000834002112a92349e04d000c50aa0d02771340021500084c006102a1244a80d5000a54a94932a42449184900182800209000844a848d245124003142a024091049000854 14 16383 6 63 11 2047 22 4194303
def cc_35_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x86cfd1f83e17c0f45ac3325cab4560aa2504a0138a7042c841009e23c0744ca0cd1442805009112020413002 0x171344b852e5be9524224800c28002125b8532da28961018aec0a5b88d2da4696eb44b6cae5b2552d52996a13c00296582062ba0286f81c258085aed100085800c203780e12a0424146920a346d8142e00914e05084024b441a43e0e9d806d6802ab3c1359a07acb02566a34b281a00a092ca24965a34b24220700d0040496aa3db511d5a68dad246b67234878253ae119b5074b78365341520e09acc03d64012b1122584492c446961234b19a258a972c34a800d28b0492001092bd2895d814 11 2047 4 15 10 1023 21 2097151
def cc_35_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9050d5fa3786a4cc998321640b1958a835009c4d69a0340680d0137224404620a21042003883402404008001 0x221070ed034bf91a003160008a910048764225c04a2da24962028af4125f8d12ef4b974a4cb911e5be4a2d924961828af0123700a173048a802842c125f00d2f407579036bdc155ec098e103c4c012834125e88d21706906024bc8925d28f6e44757d236be51adea8d2f3095788466dc1d2e40d94f054850263800f12e04aef4b97724cbb51e0014a2ec24800c28002120030e00086972a34b99a25d295000c896a92400614001092e548920924b951a5ccd12e44a800634b50925c09124124970234 11 2047 4 15 10 1023 21 2097151
def cc_35_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x830dfc47d09ec27909e017315bc446a518041150403c14f003c00e823904d443500c831e50684180848612004800a2020207041c00604006 0xb94d0320240c7c8c325350c8cd0321250c7891000a4cb988f000a4cb988f0018480021130f120c348c3190540021113903468409001b4c43c9317714cc2c4833245ecc516b30456cb914b2d35ac9cd5b1b34eb9cd372625ac7495b1c24eba89371c23ec6c8e714232c488c70a230c685340094994851400941a444f67a1359c04b647125890169de0560021371804a00612401848c5c11800845002110018416ec0e97603654c0a90e0263900789c012be89531524cb4c491ba0385d40d2f9254c4c932d21245480e10d034be04d2d1014be04d2f7244b404930f044c38092f6144c304f2cf014c209370324abf891afc245bd49131123ec408f66412db884aadd126b5c496ce12488c129dd046c340eb0b036b180aabf02638c0789b012888161db05400612000844b94912dc124c20d1302254b844a2db124b140a2be024c1812b050466e40e9740365440a90c02638807899012b9491301124b948d301234c0cd13022540024a3001240060a000824 14 16383 6 63 11 2047 22 4194303
def cc_35_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc015e0ae05700b60d51a9072c792148063828e44211e0ce046432048f047023801810c005041840a084042000820400008000000 0x60a00082400616000854c808d33b124cec9133c354cb091000928ce849001828002092e623000612000844b98d12ef25cc0895000928908490018280020900082c006080008240064b34335ad08d5b4134ed00d371b345b8cd0b3f25ecf896b3d256ce494b38246c6c9173723eb8c8f67113d9284d66612d0024a7361250024862505a78c159bc04a5e01195403a4400d80082dcd40a8018290060a33402600209400824006084e501e27404801848002111e10540060e00083400616000854cacd13241447801132a454cb0d1323254c948d000938cbc4d1df0540060e000834c0c8c320244c7c8d32b134b9491329124cb0d432a340ca09431e244c0c8c31f344c808d324124b9491322124 13 8191 6 63 11 2047 22 4194303
def cc_35_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03d83ec0f40f41b905c80e407107881c01d4341a6002fc1781ba09c04d826c0350578cb42580ab043c81810a08404182003 0xd749135b244d7cd535e24cd7091001928d6849000824d584d354014d5891354244d60d535714cd545100192c00206353014e58d777c35ae88d5ba0355e60d539725ee589779524ee4c9379024cce492b8e246e3091780244bac90b7f23edf08f66812dddc4a8009290024a371126dbc497601240024862905a79c159be04a5fc1195603a4500d80082dd640a8018290060a35202600209400824006084e901e28404aee344d2cd02ee348006120008440060e00083400616000854c7c8d34a134d28d134b454c948d000938d244d0018380020d00083c0060c0008340068f35045ad3d15b4e35ed34d6b4c356d20d4b3734eba0d374124ad009271c246ba09071c236ce08d69214d9f45165613d0024e7471350024c62705a794159bd04a5e81180083dd180e8018390060e3450360020d4008340060c55502a448098e701e27c04aed234cf090315234c4c912ed24800612000844 13 8191 6 63 11 2047 22 4194303
def cc_35_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e518612402801001f8b966a8d41a0b40662ae149245462885011e23c0744e81762e0584a11402623d016802 0x190234914926409137e6a9bea440031a6da4937946922924de5226f6d537a499bc244918920030a000849ba93cdcc9a6b606354029baa44dcd226ecd536e2b9ba14cdc8a26da4f000a59ad018d4c0a1da070a5021b835400216003080ec038520109152248a9122b070f48345601422c0936a049b483ada01b3820a98104db301ed90096cc9100f069b1824d8c9a6c891072089b1034038126dc9376d495b6246dad22ece9122a094f40467001d3000d9570548a826d940f6c204b5d469ad924 11 2047 4 15 10 1023 21 2097151
def cc_35_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60d22d01c84c80c239b49628e48648227667607606686225855044083e13a23623603413402862612032001e104d002 0x7104936a029c4124e1d1a6d24939d069ce024e68a670c49368029cfa4ee7926f288f73c475c7a36e351af0a8d26c25bbd92add8936e049767249cd84ae642338a0e98606daf82ad60131e2078aa02400c48002226fcd5000ca9c5a44db8923881218408800c380021a6408d375249ca354cb1226f44a374249af028d5c1245c129ec08dc903ae441b2b60a91a04c7801e2a0093860a183049c7a5400624001111c2070c1034de4946e64935d051ab024e35aa716972ee499bea3cde0946e44935c051aa824c812245a0e1eb068ad0284641271009387075c3036e1015704098ef03c5381269c1a708911af088d3024e08a27169377d495c5246e2522f0a9122c094f5046e0c1d7020d9590548c0263b80f14c0480185000424 12 4095 5 31 10 1023 21 2097151
def cc_35_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x94924c192063c38c0e282831e0428005fc15b91603550d3094b052c0490924047090c44108fc23d08f013714cc40aa428005141400014000 0xee117b9645df14d77c4355cc8d37c3349f08d1748341ef496bbc259ea895b96251ea891bbb245acc576a215597853400949f04514009418c8169f3056002137c004a00612401848efc11800845002110018417240e98d03657c0a9200263d4078ae012e8c913a1254df890001858002152ed2380060e00083400612000844df8d52ee24ccb091000928918490018280020900082c006080008240064b3bd35eef0d77a9355df0d4b4334ac98d1bbb256ea4957ba24ecf892bb9246bfc90bb823edf08f67313d9384d66e12d0024a7b71250024863105a7c4159c704a62c1195e03a4780d80082ded80a8018290060a3b502600209400824006084f301e2b0048018480021118a034ebcd13221346240d3ae454c08d5321244c948d000938ec84d1880440060e000834cf09031f234ebc4d320234eb449302450eb8d03ac250c788d000b5cdf8d3000a5cdf88f0018580021539d130e6c90000854514113a703484009001c5c474d71f015ce644c3a945edfd177b335dd34d6730355ec4d47b034deacd17aa25ee5c977aa24eea4927a2242e8090798240d088eb1d236ea05740095996855400951ac85369f1459c84b64b125002177a605a00616401858e9415800855002150018518c0129ef0467180e9870365740a91c0263c8078ab012e8c9738a234db04922f0487b8113a125ce249136b1245700e11b034 14 16383 6 63 11 2047 22 4194303
def cc_35_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60e302e8d740b80da0ad01641aa248363051808c045062811017c33c09e00f00760bb01d02d061748a044821830810208082001 0x7be028f780e9ee81b3db02e7b204458c0689480b3db344098068f60051ec11a3d93440f608812c0d1eb80a3e334d7c4694f84d19f01a2bdc3444680947e0118e601d1900367b405cf58088b100d1280167a4468f404d1e91a23d03447a88a8f4c8e1e891a00193879e2680020d1e58923c9024796688f24d11e6a2a001a3c798250f28490004143c80248168bb02116a0ba2b41545581a8a9030d7a059aec0a34e81069ad208f60311d4052398044710008d9ff11abf12345d6462a4c4f5f609d000939001270f984d9f209abd51340012628cc168fb82b1cb04a31e08c0020f5e701d001839003070f1c0d80041a8008340030625800a8938130f701e160024bbd151a59a02ef35c0030700020d000c2c00085400109800610000422001b4c 13 8191 6 63 11 2047 23 8388607
def cc_35_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x86b08608bf27a4f41e0bc06ccd4591b2062293511220440844db1742e0584b01511b02c83285108208801000 0xffd150018380020d1640284a80931f344c7cd12370387ec0d1cf03864c0d3f9024fe00ebf7036fd40abf30263f4078b60124fc0d3f53445241113e034fccd13fd34dff0d2bfb346fe8d17f63448d8129fa0467380e992036fd00abf20263f0078b5012fb88d278134fb8d13f0454fbc8e3ed2349e44d0018380020d3ea128fa0493d0028f24093ea344fa0d13eb454f8c973e224c0028f3e9128f9c493cf028f20090fb01c2d0043e54540020f0018303e8070b30109e0d12783448d40e1f90347340e191034 11 2047 4 15 11 2047 22 4194303
def cc_35_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d262c28a06145811162958014c553013854e013804d052c247111c0440cc142e08a84280898222108021a1858416005800e202840220002 0x1d61aa3283446044a8cb09100049441f1242600680060a0004120018580010a90448c2081a00008543640888680d20e012001c5c3306b88009720711842145e8148bb088d7a061aec2234e84269305cd0a0a9a0c0d3408404bacf89659812ac1e25178849aeac915a791eb2723583a2ba002565448aa80095156c29aa9c5154d89ea821350010bb06c16800c2c8018588340ac0021540042a0018514740947fc118e901d1970362d00544bc0988000f0ba0128306b8fec8d1f089a2390483fc089058d71fd11a3e01343a2090658111fc8923f91247be048fe08d1ef09a41203482204903c931fb8923dd02482869d04cd35a591ec0723a80246cffc8d5fb11a29713d7e0274fac4d9f289abdc134820095038119ea01d3cd0362ce0544b80987f80f0b901200309000211204a2a000b547fa468f8c4d000c1c00083463e4689e04d204a2a000b447f8468f884d18f91a3ea13480e8a8c948d1f789c3e91347a6070f300d0b301c12c0340030500020911c0251fc0463a00746500da020154030261fc03c2dc049f70943e81247a4050f2c09200a2a3fd25c7f8498bb48f1f68943e71247a2050f28090b281412b024 14 16383 6 63 11 2047 23 8388607
def cc_35_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xda1eb0b485a01ce0c3921030417c1b71da06c826012f057022a41010608186003 0x5de4b80060a00041200184800108800213000c200008440036990a517a05a2ec2c35a8566b3088d5a059a8c2234685468af14975d812ab3224d8644930c49159c920ab715d5542aaa34534004a4c301450012828f01690182b00084d85e09400612400c2442e04600108a00211000c209d403a33606c5ac0a89a81310301e17a025060d120b1aa4093400030b000215204a2a2ed23864a4680024e13c89a001838001068bb893000c140008240030700020d00041e0018300010680068f21622f42b45d8428ab02114a151ab42135585269d020d35a8126b2d24569a47b0a08e61391aaff23153829aa145154c89e80093984c26a0024c51d82d2010563a60946641180041ec2503a0030720060e21201b0008350010680060c4b481513302620203c2ec048005ae40934c0016b9024d3000c2c000854264048eb49119491a131024 13 8191 6 63 11 2047 23 8388607
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_35_33 (Nat.sub p 1056)) (cc_35_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_35_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_35_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_35_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_35_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_35_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_35_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_35_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_35_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_35_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_35_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_35_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_35_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_35_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_35_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_35_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_35_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_35_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_35_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_35_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_35_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_35_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_35_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_35_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_35_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_35_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_35_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_35_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_35_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_35_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0x21724985c9161714585c12a17046002d3e1245e84917612356848d3a122398488d6121358480ea12036002d2e0d34e834d260d25d83e4920d2518345760e02483416a0d056002d1e0c35c78f15a0b35c78f1560734e81cd36088348220920704a81e9320704678f151e3b5e78ed75e3b4e813151e3b4d80f151e3a3a78e8e60182a806099e3a38803151e3a367ff151e3a357e4d35f934a7e4d19f93457f2091fb83a7ee0d9f93447ead11f902a7e6d11f902678e8d1f6c547da8e1f73447da8d1e393a7cf151f53447ce4a1f43447ce491e39367cb151e39357acd35eb34a7acd19eb3457be051ee83a7ba0d9eb3447b6d11eb02e7aed11ec2347ae051eb02278e4d1e7c5479e8e1e934479e8d1e834479e4d1e383a791151e4128796d11e4124792d11e402478e0d800b4377ed75dfb5577ed25dfb4577e515df84a77e11800a4f76ad79dab5d76a959daa4e76a919daa3e76a495da82a76a09800a4b74ad75d913474ad45d2b4d75e4d1d634075a491d625074ad15d2a4e74a925d295d74e0d1d285a74a15800a47746971a9356742971a9355732939cca4d7380d1ce024732129cd14c732119a93546a4979a925d6a4939ca3546a4935c883a7220d9a924c71e951a924671ad51a9245702935c0a46702915c402470c0e9c3036702911c22447020e9c11447020d9a92446a48f9beb546fa911a923d6f0d51bc24c6f2911bc2446a44a9b93546ea911b914c6e6911b91446a4499b83546a4495b0a4d6c2929b0a466c2915b50246d00e9b40366c2911b32446c2079b12446c64d1b10346c2049a91246b4d51ad24c6ba911ad2446b6911ad1246a40a9a9b546a6531ab2446a6511aa2446a6051a902600290da2c5a68b159a2b5e68ad69a2b56693151a53446924d1a2b5268a4d5a283a68a0d800a3f668d699a356668d399a34d6689799a25a6689599d3546769119d1246689499a2466688f99a1256680a99a0260028ed8bc5e62f1698bc5665e4d18bc5262ed69943506564d1943406524919425062ed598ba5a63cd419212463cd019112463c9418fa4063e8c18f24462e9598ba3e62e8e58b94d6321518b84a62e11800a3762a9315cb466269315cb456168f985a3d61c111870246160e98613c6160d95cb44572979843445729758284a60a1195ca5c600d11802546028d1801245729697f2345729597e34457295578a365e28d57c0345ec0a97b0265e28d17a2345e2129791245e21195ca545d89717624c5d88f1761245729495ca4e5d29515ca4d5728f9723445ca8d1722545728f56fb445be971702345be9515c92a5b2d116e2345b25716d2345b25515c9265aed115c9255908f56423a5908d9642355a20d16782a59e0996423459a8d16401e5928d1651245921116401257249160b4458297162234582951612345824915c82a574d115d15c57a8d15d1545768d15d01457209800a33560d7558355560d2558345560975582555609255824500253d4f35d5588e15623453cd454f34d5528d15434053cd154f25d5489315224453c9454f24d5428d15024053c9154f14e00251d47c5a51f15947b5e51ed6947b565291514a23852ad114a23451ed4947a4d51e91547a3951e8d40093f4eb1793ac5a514971452504eb15943a3850e8d13ac524ead6942234506d013ab564ea9353fa5c4fe9513aa414ea8f53e2444f68c13aa354eed413c2304ee9113a9564ea4f8009374c0d69303564c0d29303464c09793025a4c095934b544d2931352444d2911302524c09393024a4c091930b444c2971312344c2951302420024bd1f35e47cd692db5c4b6d411f3564b09312c24447cd491f34e47cd2929c584a71411f3464a09712825447cd091f25a49a8d12624047c9591f24a4929112423047c9192225048a4c12214447c559202404824812013447c5191f12e00249d0434f410d2d043474691511a23846ed111a23446ad111a134410d0d0424f41092d04247454d511524c45a911152444569111512441090d140344108fd130244108ed0423743ad110ea5c4428d10ea5443e8d10e92443a0910423342a9290aa4642a4f50a92942c5110b01442a485040364128e904a36412529049464124f90523441a49105144416491050144124c904026002129031353ac9350235c3ac8fd0135c3ac8ed0024c3ac8dcfc3443f0970fc1283f68d0fc1243f28d0fc0243ac8ccfb2353ac534fa35c3ac4fcf925c3ac4ecf814c3ac4dcf42443d0570f413c3d64d0f41343d24d0f40143ac4ccf325c3ac4bcf215c3ac4acefb5c3bed20f00243bed00eb1273ae8d0eb95c3ae530ed1243ae510ec1243ae050eb123002118d034f340d2cd0347399150e623839ed10e623439ad10e6134340d0ce504434093ce402434092cd024737ed50dfa4c386910dfa44382910df92437e090d02433408fcd023b3408dcdab4436a970dc23436a950db23436a490d023335a8f4d6a3535a534d693935c4d0d701435a4c4d0046342928d0a46342538d224434e4d0d213434a4d0d2014342508d093a3424d8d00260020e8cf1252dcd28ce3582dc93ccd24c2dc92ccc3482dc91cc8354320930c8128326910c8124322910c80242dc90cc73482dc53cc614c2dc52cc425c312090c42502dc51cc0254300530c013c306510c0134302510c00142dc50cbea4a2fa918b713d2f6930b712f2f2930b712b2ee4f0b71272de8d0b795c2e6490b79542de530b81242de050b71230020d8b6044270d3cb5034270d2c9c3472c3150b0a382cad10b0a342c6d10b09342c20d09c34327093c9c24b27091cabb542ae930ad2442ae910ac2442ae4909c2432708fc9c23b2708dca6b4429a970a823429a950a723429a4909c23328a934a2a39290490a402428a8c4a293d28a4d49c046272d289cb462729389e34427e8d09e12427a8d09e0242729089c92d2724949c0360020a89b24820cd3c9a23820cd2c9815c2620509815020cd1c944542508e094138256d1094134252d109403420cd0c9313620c9289194a2465188323a2429608314f23e4f08314b23a9208314722a9508a94c2325108a94422a4f08b14422a050831432269208313f2224f08313b21e8e08313720e9108395c2164d08395420e4f08413420e0508313300209882044180d3c81034180d2c603471f11507c2381fad107c2341f6d107c1341f2d107c034180d0c7b04418093c7a02418092c602471d4d507524c1de910752441da910751241d69107502418090c740341808fc730241808ec602371b8d106e25c1c28d06e2541be8d06e1241ba8d06e0241808cc6aa4d1aa8f46aa351aa5346a93d1aa4d460046198d286914c198d186624a1989186613d1984b4661251800d860a4a19293060a461828e8633481828d86094a1825186093a1824d8600260020785f044004d3c5e034004d2c013471631505c0241628e05b3441628d05a3441624d0593441620d00134315e1100124f15a0900124b00491c513541520d05124c14e9105124414a910511241469105102400490c500340048fc4f0240048ec01237126d104d0441269704c2341269504b2341264904a234126090012331089344223d1088e4422351184a0461241088c44214d1084f4421391084d44293c10a4d04213100411833a3f0ce8ec33a370f6d103d9280fa8d03d9240f609033a330ce4fc3393b0ce4dc392440e44f03a1340e44d0390140ce4cc3392f0ce4ac339270d08d03414c0d6490341440d2490340140ce48c010440aad282ab460aa9382aa4a0aa9182eb440ba4a02f2340ba4902aa420aa4f42a92d0aa4a42a9250ac5302b1440aa4840103606e8fc1ba3b06e8dc25b440964a027234096490262340960901ba3306e4fc1b93b06e4dc20a440824f0221340824d0211340820501b93306e4bc1b92b06e49c1c2340705301d1240705101c01406e48c01034044928112460448e8112360445381114a04451815a440564f0161340564d0111420444f81113a0444d811a34046530121240465101113200409801a3f0068ec01a37030d100c1280368d00c1240328d00c0240068cc0193f0064ec0193701c9100713c0224d00713401e4d0070140064cc0192f0064ac019270088d00214c00e4900214400a4900201400648c010240020480001f 11 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 1075 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 64 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_2 : treeBlockF 64 96 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_3 : treeBlockF 96 128 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_4 : treeBlockF 128 160 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_5 : treeBlockF 160 192 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_6 : treeBlockF 192 224 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_7 : treeBlockF 224 256 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_8 : treeBlockF 256 288 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_9 : treeBlockF 288 320 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_10 : treeBlockF 320 352 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_11 : treeBlockF 352 384 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_12 : treeBlockF 384 416 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_13 : treeBlockF 416 448 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_14 : treeBlockF 448 480 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_15 : treeBlockF 480 512 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_16 : treeBlockF 512 544 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_17 : treeBlockF 544 576 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_18 : treeBlockF 576 608 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_19 : treeBlockF 608 640 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_20 : treeBlockF 640 672 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_21 : treeBlockF 672 704 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_22 : treeBlockF 704 736 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_23 : treeBlockF 736 768 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_24 : treeBlockF 768 800 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_25 : treeBlockF 800 832 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_26 : treeBlockF 832 864 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_27 : treeBlockF 864 896 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_28 : treeBlockF 896 928 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_29 : treeBlockF 928 960 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_30 : treeBlockF 960 992 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_33 : treeBlockF 1056 1075 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nj_35_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_1 (fun _ h1 h2 => treeBlockF_at nb_35_2 h1 h2)
theorem nj_35_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_2 (fun _ h1 h2 => treeBlockF_at nb_35_3 h1 h2)
theorem nj_35_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_3 (fun _ h1 h2 => treeBlockF_at nb_35_4 h1 h2)
theorem nj_35_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_4 (fun _ h1 h2 => treeBlockF_at nb_35_5 h1 h2)
theorem nj_35_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_5 (fun _ h1 h2 => treeBlockF_at nb_35_6 h1 h2)
theorem nj_35_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_6 (fun _ h1 h2 => treeBlockF_at nb_35_7 h1 h2)
theorem nj_35_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_7 (fun _ h1 h2 => treeBlockF_at nb_35_8 h1 h2)
theorem nj_35_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_8 (fun _ h1 h2 => treeBlockF_at nb_35_9 h1 h2)
theorem nj_35_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_9 (fun _ h1 h2 => treeBlockF_at nb_35_10 h1 h2)
theorem nj_35_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_10 (fun _ h1 h2 => treeBlockF_at nb_35_11 h1 h2)
theorem nj_35_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_11 (fun _ h1 h2 => treeBlockF_at nb_35_12 h1 h2)
theorem nj_35_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_12 (fun _ h1 h2 => treeBlockF_at nb_35_13 h1 h2)
theorem nj_35_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_13 (fun _ h1 h2 => treeBlockF_at nb_35_14 h1 h2)
theorem nj_35_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_14 (fun _ h1 h2 => treeBlockF_at nb_35_15 h1 h2)
theorem nj_35_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_15 (fun _ h1 h2 => treeBlockF_at nb_35_16 h1 h2)
theorem nj_35_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_16 (fun _ h1 h2 => treeBlockF_at nb_35_17 h1 h2)
theorem nj_35_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_17 (fun _ h1 h2 => treeBlockF_at nb_35_18 h1 h2)
theorem nj_35_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_18 (fun _ h1 h2 => treeBlockF_at nb_35_19 h1 h2)
theorem nj_35_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_19 (fun _ h1 h2 => treeBlockF_at nb_35_20 h1 h2)
theorem nj_35_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_20 (fun _ h1 h2 => treeBlockF_at nb_35_21 h1 h2)
theorem nj_35_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_21 (fun _ h1 h2 => treeBlockF_at nb_35_22 h1 h2)
theorem nj_35_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_22 (fun _ h1 h2 => treeBlockF_at nb_35_23 h1 h2)
theorem nj_35_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_23 (fun _ h1 h2 => treeBlockF_at nb_35_24 h1 h2)
theorem nj_35_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_24 (fun _ h1 h2 => treeBlockF_at nb_35_25 h1 h2)
theorem nj_35_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_25 (fun _ h1 h2 => treeBlockF_at nb_35_26 h1 h2)
theorem nj_35_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_26 (fun _ h1 h2 => treeBlockF_at nb_35_27 h1 h2)
theorem nj_35_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_27 (fun _ h1 h2 => treeBlockF_at nb_35_28 h1 h2)
theorem nj_35_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_28 (fun _ h1 h2 => treeBlockF_at nb_35_29 h1 h2)
theorem nj_35_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_29 (fun _ h1 h2 => treeBlockF_at nb_35_30 h1 h2)
theorem nj_35_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_30 (fun _ h1 h2 => treeBlockF_at nb_35_31 h1 h2)
theorem nj_35_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_31 (fun _ h1 h2 => treeBlockF_at nb_35_32 h1 h2)
theorem nj_35_33 : ∀ i, 0 ≤ i → i < 1075 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_32 (fun _ h1 h2 => treeBlockF_at nb_35_33 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 1075 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1075 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := nj_35_33
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff0000ffff0000ff
def s_36 : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def g_36 : Nat := 0x1700007f1f0000ff
def ep_36 : Nat := 0x800008000000000000000000000000000000000060000080e00000012000020100000001400004010000000
theorem epk_36 : ep_36 = edgePack 0xff0000ffff0000ff g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_8, s_8, 4, g_8)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_16
  · exact lb_8
theorem sub_36 : ∀ b ∈ bds_36, 0xff0000ffff0000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe17f03f81fc0f42fa03d01dc3ee07703a0761cb005706a85540a615302903402a004e0a7013809814c02601282920ad700d8001 0xc4802a0d00ea5c03895000528036490028240245700c94c0305100694c02c4f00a93404e9781325a04a95810a520409380fa4a03c9180d2420038f800e3d0034f400d350034b400529003494005210031680b8560031280a0460030e800c390040d800c3100409800c25001078004120241100385400308000c280100900683400811000c200030a00282401094003a4800a900022380014f008b5e020d6807b5601cd480634e016d2805346012d0800e3e0038f400d3d0014e400d350014c400d2d00349400c5a00c15800c4a0061180103e0030f40102e0030a400c2200308400c1a00305a3534f8b8d2e27b477fcd0df824f7ca92deba4774a90dc823f6fe8edb42376588cd8d94f00152d8394700150d7713f0014ed699370014cd5f12f0014ad4812700148d4104f00312d2184a46211cc504600310cb903f0030ec9803a2160dc140360030cc0982f0030ac0082700308c0041f00306c00c1700104c0001f 13 8191 6 63 10 1023 22 4194303
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0e30b103880a4852029014809e1cf0268524492049023851c08c0c506281101860bc1c6de28314008084002001000314006000 0x1f920202401f13400d2c2434e2334222a4a2124600e39006312093d181350044a1e8461e03e0043d1d82e004220041a150161ca341c13c1b9341792416024172341a14400d341583418b4000e30179341712016034159201aa4819a401923c1823416934150340041084b4f8434b8334a82347803467eb437da4f79a4e77a4b762477024357a4200e3f00e3e00e3d5514f5394b4f9474c9434c13f4b93b4b137491334792f4092d3f92b3f12734925319232f04f0044b2b047004432a83f0043b2a037004332982f2502d0042b248271d025004231b01f0041b14817004130c85400c480904400c580c0441224c11a440052811124040240b04400c3806834 13 8191 6 63 10 1023 20 1048575
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5af2bc2d2b42c1a4e9091613805e2745c16c5926418154d502e8a12448114c50140320481000400 0x31354c2d230344be972424c98902da307c092d1247e092d234b6d12c92480092eb44b8972c250ae931e824038e00630760d00e4c03931e034038d27a30038e271247e09272349ed12692480092934aa2d1a824e989080e3e038f5912d96495e02601095e02c038e2223486d1239248009221247e0921a307c0d1fa34 10 1023 4 15 10 1023 18 262143
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4340670c8390120221402800f85f03c1704e01b0b41680d01a0302600440801002004008004604200400000 0xde4b00e38f28d3c344ea493e024e8493c824f08c39934e88d3a120ea9039934e24d3812cda5136014fad3bdb42f492bba46038e40e31ec52b9146de4fb293ddc4bb5922d40f58035720756815d05733954cc533293c0106320149e8c00e34 11 2047 5 31 10 1023 18 262143
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4310c4310c42b6a0e71986609464175dc1689825c561581514c930484f33c0e1344b22c01a04001 0x4f14c9d289384f26c9a004189a028038e19518371341526808931b492361246b4692a57250aa3293c01a68010624c0a3892470469225124126379348c469148c2311c3a12489049128d229a23a924880490c531c49238234842891cd2a35a345a4e874850a8fa0d1eb79268024a640b60812c0134 10 1023 4 15 10 1023 19 524287
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d07a0721e41c0732e60c8388700e00c01802b2b135c2b05602c040c801001a32c45809112020228c50005 0x3f4687e8d2f11a5d234bf6897c532f49e5d818b90296ed10fd1a1fa34b547b688eacd1b59235b1469bed3779a56e346da68baed1359276aa4dd447da48f61c96e812acc24d9449710922602dc00557009ad812d80248a460038d2b9aa56b48ac68956971f52643a4076469524f2a09a5223073248e84928c1251a34a4688ea492881253344a54b942942812639124 11 2047 5 31 10 1023 19 524287
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe93a0dcf70d0f40d028c9c6438c61278dc264d7258551415003c4e1344d0340d0214621805108c02 0x34da200e34c824968093752663924b3049b6933189259024d947db08f62896e892acf24d9649714922782dc30557e09adc12d882401c71a6d1338925f02401c98e8490fc1269b44cd2497a091d0925e024d1688ea492ec1261018ba028e88d1d11a67b44ce2999a4f3040c5c814cb688e88d1d11a64a3dc84758e8db191ae2a34c22487e093091a61b44c124880092f00c5d014 10 1023 4 15 10 1023 19 524287
def cc_36_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9418a58818047e17c17c07c07827807805334e24c14634033e13e03453402e32832802802802612032001e1183088004 0x1a34ff454f835cfe24c01a38f0230eb244fc35801b48ee344d5250dd234db24401a4cd323cf034ed534dfa24af9249f6246f8241f723a01a3901a38f623601a31ab14da01457d13df51355f04d570454803df403501a4cd323c01a44d33447512440024f2454f124cf023cd323001b58ee354ed348d625ce9240eb24ce6124e3024d3344e5124e202474234e6344ce24ce52443f234e3344be24ce2244ea454d535ce9354e824ce7128e412400828e1024d334401a44c9124b5024 12 4095 5 31 11 2047 20 1048575
def cc_36_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80f403a01c82de1ef03703b41d226513281940ca065032038c1c01d91ec02c285e0ac0d408a003279900a8850126092040a2001 0x18388e922470490036811b23000c241d08d07e468d334400d224604922e04919348771a245894214488742341f91a34cd12202490f024771aa450d4226691123408292e4449421c48000a4c9722f4b516a588ad2b452951af490d480369c01b4d9192687c9241448b1f2418f11ec688d40329a0094900ca28025040327a019358a82f00616a1a0ac01852860270061361807c0183a00c1c8060e003064018310a0170060a80604c018220040f0060680302c0081200da03b8d11be4a10a24481a2a3e4d71e047801a347d1a73f0d35da68ade3427712340c915bc47a01a3a00d1b41c8d4034688e13d3d09a9480f48a06b033487f9a0414971b4480d323c6991e006d120669cfe34d81127404935ec47cf22396e1193a88c5ae460ae13d5309aa344b4ee24a6203d2e81a9440b48404ad3230 13 8191 6 63 11 2047 21 2097151
def cc_36_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x80060007f05e857a01e807905dc27701dc07605c4559613ca23b08c022047841d04683180858216004c313004030a1824109002010704007 0x13f1349e89a504912802793e1340040c4f00526e240711349a80a4d44926e4693614c488a2002062680294b23fa511dd248de8a4674413fa189dd084de762673a12f9c895ce049e662460183f0041d8060dc010660182f0041580609c010460181f0040d80605c01026fe34a771a3358939e048401a3e00d1e9944b50024a0182d00c12dc4d3ee06976f347b41a1d9893eca49764247af921d788feba4775c237aa91980653c0129601947004a18064fc0127601937004998064bc01256019270049180613c0309a0184b00c2500611e9808c018459902200610c0306f3103600c1a8060bc030560182700c1180207c030360181700409cbc11003689130548c81a0060c2526811205400c1c4500d003690018409411a4984d2506891804c88022498d122e0990f04494a2a49c8d24a2691605c8702a0060e01a0691d2348e11a46cd12444b92125400d220024a24024805024 14 16383 6 63 11 2047 21 2097151
def cc_36_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd47a0711da4b0358691501984f9df03e07c0f81f03e07c0d90b81602c0504a01212021943006008200800000 0x9d05432844330349c854ada309c05440034aca44ab9249b844380249b04438834aca34488449a834aba349a044adb44ad25cac25400528ab1249985448024a013ca793400418a701400f4e00f4d80a4d77245aa23da5239a9a35a2a31a913da8939a8135a693100c3d0043900c350043169a303a2341fa3469b44a4128a392400428a3024a09309f9249e814 11 2047 5 31 10 1023 20 1048575
def cc_36_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00c00b65b22b01ae1ae0ac1aa1a24a019845fd5645224a44434214013a33813232282011a31811611411211010e1007 0xbf91c5f88d0012717d1348a01a006d10ca0888003400d261d08d07e468d334400d1a5dc492ec04801a40ba9a04bc971dc4a974244c4a2f61914b0a6bd8435ac01ab5f0d480369c01b4dbd926de89141847b79239bc11a8688c40329a0194500c9e8024e40326a0093100c2d5cc1580309401849860230061061806c018359881a55015003091010446b01a528151d00696e34000c2c3b8152a60896c234b509a34c1129008874034b61a251c110ea0683f034b51a2518110800696e454b691c5ac8d00127169134a282a3c0111e206801b44a902a006122ce08951054a80225001129e0894e04400ca258c932c448800928b08925341500305160024 12 4095 5 31 11 2047 21 2097151
def cc_36_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0e50b00b800c006002e87740b615712b815c0aa15502a034c1a6052068832873779908b064c31a30b08502241100850c00a000 0xfc8d19e2400f84d1a2348680d004225467c9219d04466c9119a14c664511911346380d1902440065119613463411001b4064c901911246404c18e0246344c1972586549419424c6489118f14463011000810006d3c01b4e006d363024f8bc9362e24b8b491d002458ac90e2923f89c8ee202398788de162337e08c5f714f7d852df51477c450dee13f7984f5e413b78c4ddd71357444cdca12f7184adbf1276e448db804f00212db704700210db603f6c80f40083b6c40ddaa0350020cda302f0020ad9c02700208d9801f00206d8b01700204c018483580d1833445dc11075034608d11760441000d181454006d118823461c4d1750543c0110018484bc111190341d00d03f03460c8d18213434c11001b50604d00018583b815174044 13 8191 6 63 11 2047 22 4194303
def cc_36_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03e07c0f81c1b51e81c8588700e0099528640c2384108200c00420800f09e0382684a188610018401800 0xdf15cde954de14cdd94400418dd01400f4800740d584400f5c00f5cd604400f4400e4c00f4e00f4ddaa4d31245da239d2231ca13dd9935d603600435d603c2d2342db44d8124cf02400e3c00f4900741d3249d7a41d723d2ea35d694dc9145d604e0044dd583e004320042ace8260041ac601600f4400e4c2723427b44d2924cf02428b54d4b48d425cd3a54d3248d22402223421b44d0924cf024 11 2047 5 31 10 1023 20 1048575
def cc_36_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0398730660cc188b1043084108210420840d99b0341680c8580aa33cc780f01e0306600b090320038451005 0xef924ef23ced924ed01400f4900f41e6a49f0a41f023d53235ee94eea94dee13eec932e492ae0126ec04dc9045cd81dc7815eb15cea94cea13ce993400418e901400f4400e4c44a3445344e0924e602446b54e8348e7a5ce7254e6a48e5a40e4a44e414ce39443ca343c344e0924e20243a234e0a4039934e2b48e1b403ba54e1248e0144 11 2047 5 31 10 1023 20 1048575
def cc_36_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8858618418218207855334c34a14814804614413673413022c22c02a12812422212012000ca0c00a1081061003000000 0x5fb44808a64024f200030ff8142dda207e8d03f468fe23d7ed1d3f48d8e346a58a34855a6c28d2a1268c7534535da242293a1049b07a3e8391eb964b60d2550512682492c0a491a405b0182a7f8133fa095f904800f48755a03b85101828803b5c76c9a3b44d1d9488ea94c006a23e84f1f3268004187c80a3be4d1de488f81347bdae3ba511ed278ef934779223d64d1366889b24c7b1a73d4d35e949a572457a11cb968c5dd26cf29356501ebce0d5e5288ee93c28d1a148d11c1248f1024 12 4095 5 31 10 1023 21 2097151
def cc_36_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x80af4de83d0782e4dc0b535b0a512a250446844f19d13465ccb095120a3c4708d11a02143884306208408801 0x1c583b91520f35c87c9321d23034cd121a1248600907423431c9120b2388688d03f2342cc912012388608d0dc354838d221d3448709721b1288644900082885c090d3344006912081247f0090d33440068d2071247ec0921324c818491fa0240068e0d334483049202024006930d334482c49201024344d11c1124800090742341d08d0cf3448305320b13c810061ff01432cd10742341d08d20823d81c8ea062363988d4c52343088d0c33448104919e0240fc8d03f2342f08d0ba234 11 2047 4 15 11 2047 22 4194303
def cc_36_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x800de867905e407805dc1701dbc16f01bc06d09a8369050683d10b8f2b0c9c4260484520047431c04604170458116004c313004c0004c000 0x1263445d80f10f0344a51523f2348f84d17504c43811001838048112362448d4912343540069523b24c8e8910009288e449008024006122362348d449001c508d090001858002d7001c5e0071764235d610d652c355904d46403498f4d063c25d0989640f2558e09463724d8cc9140195d002564019550025440194d0065163205e0061763204e00612801849006120018420061057303e0060e90d0360060c81702e0060a8060260060880081e0060680181600204a2334c006d11022548989221534d006d2801b4652cd1401b448a092a2524987c91a152414088d8ee2357a4535e01456d4135ae045850d00ee2545d09111335c4089322c2408488c0d32308b0d522434840497001a4888c90001a348a8d722334c3d8950dd2348a0d720e340006970ee25484c8d0eb24434cd11c11246780922634e894d34f2345890d0801a4e52893401a4c3c891401a4288c8fa0e23d7404f5c21357344b6221256a40f59f0356980b621025 14 16383 6 63 11 2047 22 4194303
def cc_36_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe07f03d89ad0d40ea03483a01c62e303181881c016002f83685b405a02c835c2ae05702b03580aa0d015c3032c102050c184003 0x24a14c97851000818974050fe34a3b8d18f724e98c92a6224695890801a3e0068f66112d9804a65f1259704840182d0020a401825002084d32301d08d03f23434cd12591289604900082895c0925213077c492510149444d2522442304f1f01340020625001492c4824913491c0524912491c4924b23492853248144002062460143dc8fd0723b9688de562339544fe5413b94c4de4f1339384be4d12b93049e451230060fc0083b0060dc008330060bc0082b00609c0082300607c0081b00605c00813a04d3e8034b9fcd1e783439dc93e7624b9d491e6e2439b08fe6b23b9a88de6523300653c0094b00651c009430064fc0093b0064dc009330064bc0092b00649c0092300611e640460061140183f0060f40183b0060e80183796c0d8018359100d0018330060bc0182b00609c0182300207c0181b00605c008130071512f04400610105034444110018384500d001b5c0060c1283445dc0f110034 13 8191 6 63 11 2047 22 4194303
def cc_36_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a710618c037e2f0da4313602b4d4a2814e294920a2236e684b99612a25049892122229c0500000000000000 0x9f08d27a13434c112590341d00d27c344704112580340fc0d27a344678112570349f91527d2389ec8d0009389e44d2230549581122a034754151d60449540d2540449d0901e504494c0d2722349c0492520347780908c03477c092722447c00d2510249c0912500349d0d527324c9c4910009289bc4924f0447bc09001a34984110018389b40d26004497c0d24a0349780d25d0340064d26925c9a09500092899c4925c0440060a266024006d3801b4d404934ee24583c8e6232317544f5e51350060f401835 11 2047 4 15 11 2047 22 4194303
def cc_36_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x801200080020007d0df017811d827409d007305cc07205b8445a50c2400cf433718d423404cc1300cac52908a0127049c00a742020410004 0xa8c942a0150a7c5118c044a7051000934a6c05000a30a749029a140a644d02a0340024f00092c0068f000810a549329334865c92a942460d48ea92236af0d7abb35aadcd5ab3352ac4d3ab034aab0d1aa8342a9c96aa6256a9492aa42460028f800a3d00256a9e15600252a98146a5c4f80093da5c4b800929002488009210024800185a62c1580184a0a411a9603e0060f69103c0060e4018350060c8018310060c00182d0060940081d0060560f0540060e28a34470411118034a24d119e04445c0d288454006d528e234a344d223054458110018384640d0740340fc0d28a234a244d0d304400714288340006160ee0544280d001c54754151e504400697001c5e0071768f359a30d452e34da2cd26873455f0d068625da149541124da10926832450849040195d0065540194d002524019450025040185a0061663205600614632046006116640440060e915036870110f703483c152630440060e0fe0349f8d00018583b815262034 14 16383 6 63 11 2047 22 4194303
def cc_36_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3d802d1d62ac1506a04a5941282503e67c0e0da1340642c8142a80500a00e31a12484044208010020011801 0xb48d6ad1356b40d2acf346b3497acc25ab2c95ac7252b1493ac424ab0c91abf2420028f800a3d0024e800939a5c4d800931a5c4980092500616998056006128360460060f4018350060b4018290060940182165015001848af41119702c00608193044ae8d72b9350ae017001850648112b624cad491000a34a8c49001828ad0090320440060e2b20340d40b0018200c4112af458ab9142ad04c00610030034aac972aa2540028d29d1240060a2a902400248000a500025429f14463c1100092000290000940a644d02d034002512a2134a8405000b40 11 2047 5 31 11 2047 22 4194303
def cc_36_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40d10650f280920c70a2070c18213d11d846232e09604a8250128010108003c11e00f0078028514006103001410a00500280005 0x29c124a6c092df25cb7895000a44a684d29d1240060a2dd024b6c0d000b40a64492d7344678110400340fc0d2d72300f8112d8350b589119d0440f409000a4c0f00d2ec45ebad16aea456b9914ae435ab84d5800b4e002d36e024db10926ac245b70906da23db648d40095ab5455ad414e002536d413e0024e4009320024c40092aa604980185a6701580184d006124018450061040183d0060e8490360060d43a0340028d19b0440028d0390340029219a054006122ce044664112ca24cb24912a31240060a2c80240028e0380440060e2c60340dc0d2c225cb049529d1240060a2c0024 13 8191 6 63 11 2047 22 4194303
def cc_36_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21d902c03543aa04d22681283920c806383142880c402200f863719b00c065c12e01700a065001648b004842010a18110002000 0xbf08d2d713413c1104e034bf0d11a50441340d2fe454bf48e2fb234b604d1a405413011001838be80d000b44bc4112f8034bc00d000a4c12c0d000b440068f001a34bc8929a72460068e800a36bc44f6f0135c1516b04456c08d7b0035abfcd5af9352002d3800b4dbdc936f6245ac48f6f5239bd08d6bf23100252800949b5051800941b504d800935006169a30560061340184a14c118018451281100183d0060e8018390060e2f30360060d6ef0340060c401848bb411048034688152e334468411047034b8915000b44ba48e2e8234b604d1a005411811001838b9c0d19f054b940d044034b8c8d2d713410c11000b50b88d02d614410815041044 13 8191 6 63 11 2047 22 4194303
def cc_36_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x80020007a195e35605580530d4c04a2528048091c1440d0043f04fc03e04f41361cd803504cc231083a30e002c309082400510140020c002 0x6d2800b46c7c8f460235c785371d14500317800c5dca8d7729355bb0d3727349c98d16f9341c9097723255af093722249c84916c724100256800959c2055800951c20518009450061740185a6d8158018556c81500184d00612801849006123200460061171c0440061040183a1780d85c034c4cd11b00441640d312454002d5319238c608d2d81346bc150580440060e317034c54110570341680d313234b5c4d05b04400314312340b584d05d0546b4152a2124a8409000a54c3c9330e244a804d2a31240060a30d024c2c11000c50a7c49000b5c6b011000c5e0031771a35dc00d66ea355c58d471434dc44d171025db30966b7255c309470a24dc249170815e0025770814e002524009420025040093ab544d80092aa784980185d006164018550061440184d006129b1046006115aa0440060e856036002d11a9054c180d2fe34014415000b48006123030441400d1a60540060e301034006161a7054 14 16383 6 63 11 2047 22 4194303
def cc_36_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6052069012889404a025011458a045022811407e33f01f80fc07c0b818a485002218f087802c412109003061410808304084001 0x157028cfc8f73e23acf48db3c23599c129ba0465580e864036ce8973392540064a3381240140933615ccd45533014c0064b334018ccc05001934cc08f72f235cb8529bd1460064e801936d28d374734ad98d1b64345d8897b6125dd789735a25ad6495b58255d4c9534d252d3093b4a24dd248fb4723dafc4b74412a0024a400928d0449b40125cec49000921994169b9056554128630460680b73702a0060a401828cc809b31025cb4090018210031532b04417c0d2fe34018815000b5c6d015001838ca00d00185818015000c54c7815325044c7411000a5c6cc11000c54006d3001b44 13 8191 6 63 11 2047 22 4194303
def cc_36_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd370dc370c96e49de6198251941d8741d0741d0741674cd303d0f03c0c3300c01d4701c00700000 0x6c012b5f08cad03a1a01b6ba95000a51ae124006146b6090018b0de8549a024376113524b9a5a4cd211e68a4a3422499c828cd4122b20a25e069a5a3dd211d6ae8db5646baa84ad50232b00e86706da925cd45266a08f000a51a79240061469c0906508800c380341a69695000c899f924cc01269095000c699f124d192e68a9529d24800c28cd012686573422a99f94ccf89e0014b33803199814 10 1023 4 15 10 1023 21 2097151
def cc_36_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc05b0ed03680ae1d7027133809814c025832038824306006fc17a13911b84d816a0b5009464801c20e005082800c20114002000 0x61237e0441f40d1c5054dd0d11c40441f00d373454dd4d13702340024e37a13470c1507b0440060e379034708153770341e40d36f234dd04d078044dd4d4373340db8910770541d80d36f344704110750341d00d36f2301cc11370350db8911c00441c809000a4c1bc0d000a4c1a80d37d45edf116b7b456de114b7635adc8d5b6b34ed24d377125adb495b6c24ed309376c23edac8e766232d908c76a14d002526ac145002506f613db644d6cf12da904966a05a6fc15b6904d0061240a0450061057a03d5700e87e0364680d469034d5c9536724ccf44915b038d589536524ccf04932f0249a4161bc05400612363044d7495346128d0c4933a028cd80924a034 13 8191 6 63 11 2047 22 4194303
def cc_36_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81f20b787b81d61eb03191881c405f0ee85740b80d6199c6c81620b005782bc05622b01502a8054025152027863c01c08e0001c 0x1cd0540060e39f034006161ce054dbc8d39b13422811089034e6cd11cc0442200d39c454dc08d000938e684d1cb05421c11001838e640d082044e58150650440340d0653440068f001a34e48929ce2460068e801a36be00f6db035e8d16ba2456e80d7b9e35ae74d5b98352e0cd3b4a34de3492b8c249db091b4a241db08db84235bdc536da145ac44f400939e5c4d4009319b0169ca0565ec1355e04a23c1191e0452041100c03de540e8018390060e394036e4c0d7910340060c75023472411367234d949135024872015001848e2c111c7044dd491000928e1c49001828e1809080034d489735d2540024a29d1240060a005024e080b001820e3cd6b8e356e34d3b8c34ddacd1747342e2897b8925ae2095b85252e1091b6b245e0c8fb4723db404f6a5135b104b400929e04494009219ac169c60565741287f04607c0b401829e0009401821 13 8191 6 63 11 2047 22 4194303
def cc_36_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa804f167813c0903c8024012008e0c701f90fc07e03f01d0ae807403a01d00d066803401a00cc15a309904801830810400008000 0xefd2677c912a324800c28eb412770573bc299dd944edc9e0014b3b1031d60149c01c770937b7495db246ed522cde129d208cb083a2681b766933b248800d28ec492010093a92b9d794ceb8a20034b3ad031d6014006a2752937a848a00d4a006a374e4e89d26de8b5df01ad7aad5bd36abe925ef452ef9e93bce49be5a4ce152579491bc948be1a44d35217848fbc047b6392def4950014a400a51dd126ee492f6849000a433705a7442b2be1289908c1082dec0150030a401851d5826ea812f4c09001843a8b447402a7480d39c68046854d45a4003123a108845834 13 8191 6 63 10 1023 21 2097151
def cc_36_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60e00ee09682b20d806c00d636a03111880b44541a6113008843a29c04e006042820d1c6803011800b045800c80600300006000 0x28c0d36f234f784d0a4044d75143dd340db88d0a6054002d71dd044002971d8044f6917bc245df90d779e359decd57e1351f7cd37dc345f6c97bd225df6c93bda249f5490bd3241e388eb6d236f6457400959adc55400951c8c53709145b444b6a6125f601740185903c15401851a141367504a78c11a3304575c1116403a27c0dbd625cf1c8d3b61249d0123d425cf18913b5124ea0091d505400612012044002953c8244ee0493a902458c1209c0440060e3d0034dd4913bf128ef0493b3028ebc091400449cc129d4046f340ebcc0360061209d0445880e09b034f209735124cf048f3be128eec493b2028eb80927203853c113c824df0492bc7246f189167104a74c11bc503af100dbc12440028d3b7124 13 8191 6 63 11 2047 22 4194303
def cc_36_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xed5f603987c42e206d13585a81d40670f285940c80de19dc6e81720b805c00d04660ad19680ac25600f707022c31600224100002 0x43f45d8768b513515a25a2ac424548826bd0fcd761f1a743b34d73047b0e48ea1c11cc3723886a46d0cc8d61411a34d2315f227b08c4e80049c80093883a26d06c4d60809a0009315180ba9e01690b02b23d0553f00a8618134b40250e004624808a2bc110be01ec0903a0030720060e20081b4000357fe0680060c5a922a3fd044156068e70d005702a35235c3d00a80060e1fd01a0018581580a879c150ea82a0120447ec06875515000da6001b44003694006d19f911e8ac23564a09ac2c115f4a2f3d145d7f86bafecd55be9a6bf93497f068ae60d05f792d3ee2597b64acf44945ed9233ed2456482bac285555e0a68009497ee28a0025054302ea7705a3dc0ac8dc154f302a01104d7ea09400612400c243f40467e608afc411000c2096603a15406cf58911ea12a1e50446a04702a411000c1c3ec034150068d44931ba9220009285462480060a0040123e802c003040fbcd79f71aebda3557806a4e3cd29b89a33ed2567b44aafac939c49253ea2466b4484fa48f9e011ead213d54e26ab304b400494be71250012429d8168f202b16504a14e08c0980b400c14be60250030422940d1ef1a21e2044144068f75151ae9aa370234001270f8c4d0f082a0a1044003070f880d1f00220a0034 13 8191 6 63 11 2047 23 8388607
def cc_36_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xb874aa88ce39a328e48c6386700df8be17c0e5557a734e098519a213e65e0a194026240c800f118612020004 0x107cd10ff8220b90348448a90649720b926000a3c840251078490ff02a0b80448140510080905b82241c4543fa0a82d81101f91a2d73448340882f80d01f91a2d73444020890600d05982227a03843006838c110b501c0e203407e0680fc0d20a01ec1303a82406c4980d45881a41934d82e695058d1a0a9a2c1134451a09a9e41290b82323e0453f208861c0f4b481d0e103624a06a2c00d20691a40b1341a60881d00d2069a21c10440ea0680fc0d2059a219e04408006903d1520711c40c2340032710284d11182a0f004422806834cd12030924030240e8269018d10e08a207513407e26900cd10cf0a20401348108a888cd50781a2001a3c80e2510144920201440202400349400691800d1d001a36 11 2047 4 15 11 2047 23 8388607
def cc_36_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd67a0f29df6b87522a050496b06a00bd3782e4dc0b53646bcd70ad15a0a14cf9632c0544918a80aa10409801 0x10782a001838232068dbc8d16b89a0d30441a66890c04920c01243d4540016890bc8d20b89a20e054878088dbc8d21089a0d10448748a8dc08d21309c42013441a0a83401120701c4070344fa09486c118b681d0e703684a25107c4906782240d02880c0490d91521892e42f24c6a04790904a20f09220a0541980890300a2028120cb0448688a8824150650220742346de6890c81106701a0742346de68882c1121801a0c70444f80708680d07302216c0381ca0681d00d03a01a42c03d8560750a80d89401a8c503486269b0bcd2a171a342d345852688a381353d82521904647e08a814110c401e96b03a1c806c49c0d46201a4252345ae26830c1106101a4253444080883040d213a2a426238848468b604d10182a0c00440030710100d21089441f12417e08902c0a2018120bc0348426888001105d81a0ba034 11 2047 4 15 11 2047 23 8388607
def cc_36_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40268a778dd03710dc406f09bc06f01a4669019c265098445b18da53600c063000a862a00a802904983260088422007c30c4c243060c006 0x8bc69d0f0d087f1250ee2460034740068d9d209eb7713560c07ab940d634a2f46745d8b48ab0ed14a331ab45a3558ca69d0ecd35d1926b7624573c47b1908e63191ab5a23160a29ab905158009e8009398c426a0024c54782ea8005a44e0ac9001551002a17004a1de08c6100f63081d0018390030711800da2f81ac5d034003062002d721e9a60f60540016b90f4d307902a0018588b20a8d74951ba9220009288ae2480060a22b0120018588a80a911cd007702a4453401dc0a854c1113101a001c5c1da6b83c8d310f92e0f624c88646116917a1f22ec5b35e8826bb16cd3a2d1a4c4d342896683108d022c12eb892596f64ab154945fd926bdc24574447adc88d6298ae8009595d42aa002545948a6b1114560827ab844d62902ec5105a0030b20061622802b12c0552000a80061453f82521e0462de0743b00da271ae42e23482c2683701513f02421d0448986b90b48d20a89a0ea0542dc0903a41122482242c23482826834c1121591a4131341a60891180d22212642a124824049128d3a241a6b9c23d8744750d88da1a11ac292345fc27b09c4ea1109b41c13582226911c1362282544304625208a35c1120781d4080360030904bc1106b01a0d33448642490680921ea2a000b548624690644d22002a0d5044 14 16383 6 63 11 2047 23 8388607
def cc_36_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x4c06583281901450e280eca3119608b0050222188243821810a08308006000 0x35225c1ea0683d00d0978220f70348806b8006d307b122001b4a00368d1a09262012090123d1dc46aff4535f00a2b2b04d62a08b19517a1fa2ec6935a8ce6b316cd5a1f9a8c5b3468cc68aff0975ef92ab7d24d8e24931c0915c2920b2a15d6282aabb0534004a4c6f145001282a041691482b12e04d8dc09400612400c2446d0468d808b1ac11000c2098903d2e20743ec0d89501a8f303489c6891780d2261aa46805487a6800061607702a43d4546a0470dc08d00049c2d81344460a83c011000c1c1140346a24988881511082a14a0542320683c8d521e126001a3c 13 8191 6 63 11 2047 23 8388607
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_35 (Nat.sub p 1120)) (cc_36_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_36_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_36_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_36_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_36_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_36_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_36_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_36_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_36_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_36_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_36_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_36_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_36_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_36_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_36_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_36_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_36_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_36_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_36_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_36_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_36_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_36_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_36_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_36_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_36_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_36_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_36_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_36_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_36_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x8d692635a458d65163584a8d611a358458d611000b4f8bb17a340548bb1762eb568bad3a2ea398ba8d62e9358ba0ea2e8368ba0d62f34e8ba0d000b4b8a0d3a283498b21522825d8ac4922b0248a09462a0548a05762805d8a016a28056002d1e2735c7ff15a2635c7ff15621b4e89211221b4d8861362303488612a2224c886119ffc547fed7a200547fed75ffb4e8791521e0447fed361d4547fe8e9ffa397fe8e21b4547fe8da1a4547fe8d619044852d3618034852d2a14b46852d161503d8540ea15036852d11ffa348491521223884ad12122347fe4ea0f454842d120f12883ed120f1247fe4da0e4547fe4d60d044822d360c034822d2a08b46822d160903d8240ea09036822d11ff9348151520523881ad1205234816d12051347fe0ea014548044a20334480449201028806d12010247fe0d9ff8357fe0d000b437fa111f8b5d7e2d55fd0347e2d25f8b457e2515fb0347e2129f88467e2115f923d7e211000a4f7ccd79f335d7cc959f60347cc939f32467cc8f9f402c7cc495f302500292dec35d7c44d1f10347b0d45f00447b0d35ef1347bad01ec3457b0939ec2497b0575ec05d00291deb25c74cd59ea25c74cd55d325e74c975e803474c939d324d7980e9e603674c931d324674c915e224d788919e22457880e9e203674c911d323e782911d323d77c931df24474c4a9dd94c776511d312674c495daa4d76a929daa4676a915d3124762931d8a44762491d302a758531d6144758061d601474c099d302574e935d3a4574e4e9d302400290dd2034723169c8c56742111c8b5e73e0d1c8b5a722d59ccc54736d11cc9347320d1c8b527224d5cb0547220e9c88367220d5c924a7220d000a3f700d69c0356700d39c034d716111c025e700969c025670c491c3024700949c02467008f9c102c700495c00250028edbf0446d3179b4c5a6d3159bc9346f20d1b4c526ee0d1b4b5a6e6d41ba1346e6d01b4b566d2969b73506de8c1b72446d2959b4a3e6d28e5b494d6d213400a376ce93196b466ca93196b456c611196a5e65a975af84a6be11996a5c6b6951ad9246b609196a5a65a95996a556a88d9aa2356a8129aa04665a951a725c69c931a723c69c491a702465a94996a4e69695196a4d65a8f9a425465a8f5a2a5c68a9519692a684571a115465a499969256788f59e23a6788d99e23565a4919c25c6709519c12465a0a99995c666551998186660519682665a0959723d65c8d59714a65a09000a336561118e35d638d5594034638d258e34564a1118e25d6389558e2496389158e04663a8f58e94d63a5158e04400253d8435d62e8e18ba3462e0d18435162a1118434d6268d189340610d158425d61a93186a4461a091842516161118424d6109158414e00251d830345df16977c5660611177b5e6020d177b5a5ded597d4545f48e17e3445f48d17d0345ded497c0345de93577a455de8e577a355de0d97824a5e04f5781355de0d00093f5da1116a45e5a91696a4565ce8e173a345ce0d16a4525ca0d16a35a5c68d1713405a8d596a24d5ba9716ea545ba0916a2415b60d16a23d5a88d56b3505ae8c16b2445a85596a13e0024dd5fb5a57ed595fb4a57ed196704457e9795fa5a57e9596424c5909116402457e9496303457e9395fa4a57e9196025c5809516002457e9080092f57a11148b5e522d695c35c570d415c05c522d595a24c5689115a024522d4959034522d3948b4a55b16156c5055a13148b4655297154a5455209148b4252296948a5652292948a4653e941509345420514f95053e511489565329014d9445360514c9405324d1489465224b94883e52a93149246526d21492365220f000927506d6546a3451a4d141b51506d2544a345124d144340506d1541a5d50695541a495069140084f488d3d2234b488d1d3cc544f28e13e3444f28d13d3444f24d12234348893d2224b48891d37b544de931392444de911382444de491222434da0d12223f4888ed222374cc971332544cc491330244888cd220464b89292e2464b84b52e1294b84952e9444ba0512e1214880d922a374ae4a12b9244ae09122a3348a4fd2293b48a4dd282444a24d12801448a4cd2292f48a4ad2292748c8d12314c4924912314448e4912301448a48d220340021291935d464d451934947c8d11f134464d051925d4729311ca44472491192514649351aa3446a4911a2404649151904e00211cc5a4f316934c5a4b31691d1635431690d1535c3168fd1435c3168ed10b4e442d3510b424428f910925442094c5a3943e930c5a3742ed110ba5c42e4a10d23442e4910c23442e090c5a333f2d34fcb4a426930fcb463f2938fca4d3f28f8fca3d3f24a90594c4164f0fc9263f24950323d40c8e9032363f2491021243f20a8ff94c3fe4f0ff8183fe050fc8263f2094fd23d3f48e8fd2363f2090c5a3131653cc594b31651cf913c3e44d0f901431650cf81343ded70c593f3da4f0f3b4e3d64d0f3b4d3ce934f3a393ce0d4c593d3ca510c593b3164dcf10243b0904ec23d3be490ef23c3b0538ec13e3b4490ed0143b04c8ec04d3164d4e915c3a4530e913c3a44d0e90143164cce5b48396970e5a54396920e6024396900c592f38e910e394c38e510c592b380d20e2024380d00e0248382900e014431649cdd15c374550dd14c374510dd01431648cc584f31611cc583f366934d9a393664d4c583d3160dcd8124356904d5a3d356534d584e3560f8c5835348d20d225c348950d224834a490d22403160bcceb48342490ceb4033a920cf24033a110c5827332910cc94c332510c581f318960cb134318940c624c326900c6244322490c8130318510c702431a4c0c604431605c008462e7178c3a3430e4d0b9c522e6d78b9b5a3048d0c1134302d00b9b562fa8e0bea342fa4d0b9b522e6934b9a452e68e4b9a352ec490bb0242e8d00ba2442e61580083f262d3c98b4b262d1cb4c542d28e0b63442d28d0b53442d24d098b432ce11098a4f26292c98a472c0930b02442c0490b002426290c98a3f2628ec98a372acd10ab25c2b28d0ab2542ae8d0ab1242628cca6a3d29a8d4a693d29a4e4a693529c4d0a701429a4c4988462668fc99a3b2668dca312828c490a30242668cc9993f2664ec999372789109e13c27e4d09e13427a4d09e0142664cc9992f2664ac999272688d09a14c26a4909a01426648c988442620d80083a25e1108645e219168864562191488635e24b1509434424a8d09334424a4d0863522189349025c240950901242189048623d2389108e1242368c08623522cd208b92422e0908b2502181788735021cd208734021c9408792421e090872402181588603e0020dc85244052d3c14b4b20e8d414b4a20a97014b47202d3880a4e20293414b461fd1507f24c052d0c7e35805293c7a24a1e89247a2411e88e87a2361e84d47a035052938784541e09307823c05292c76b541dad2014a471d693070c541c2d5070a4c1c24a072b441ca910709241c4d10712441c209014a43160d345834a1ba930583461b6930583451b08f86c23d160d105824e1609345823e1a6d105823d1a2d105812a19ad106694c19a4f058126196d105812518a8f462a3a18a8d862a3518a8d058124182d10612341824905802a172d105c94c1724f05e2341720605d2341720505802616ed10580251628f458a3a1628d858a351628d05802405290855b54156d2055b441569701494f1504f05413405252c50344140970513441468d0510241409405024c05251c4d14c1345104d13c1344d04d01405250c1493f0524ec1493712657049954126050149331225104824c0524bc4134a104d1846238104938443441128d0440241049084314c1048f8421441048f4410250524b4401340524ac149270d4d383e0240d4d083524a0f20903c2300d49183514a0e69003a1200e64d0351460e24d03812c0d44f83512e0d8510360140d44883503d0524943215c0c85503214c0c84f03201405248c2fb540bed202fb440be9701484f0aed102ba5c0b2d102d2340b24902ba500ae930148470520fc148370520bc25b4a096d1825a4e09ad102723409a49025a420964941482d05209c1db4e08e4901db42076928221240868c01da460764f41f24007e4801f1340761181d83e0760b81482506e8d01b93c06e4d01481f0549201a1440549001523c062d001523405e4d0171200544d0160340564801503405205c008360289780a25a0289581124c044910111240289480a24e0289280a2460369700da540364900a2420305300c1440281580a93c02a4d00a0460020bc09044004d780135a004d580135201a0d00134e004d2801346004d0803a5000e92001056008900022380041180102e00209c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 1138 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 224 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_7 : treeBlockF 224 256 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_8 : treeBlockF 256 288 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_9 : treeBlockF 288 320 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_10 : treeBlockF 320 352 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_11 : treeBlockF 352 384 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_12 : treeBlockF 384 416 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_13 : treeBlockF 416 448 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_14 : treeBlockF 448 480 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_15 : treeBlockF 480 512 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_16 : treeBlockF 512 544 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_17 : treeBlockF 544 576 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_18 : treeBlockF 576 608 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_19 : treeBlockF 608 640 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_20 : treeBlockF 640 672 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_21 : treeBlockF 672 704 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_22 : treeBlockF 704 736 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_23 : treeBlockF 736 768 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_24 : treeBlockF 768 800 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_25 : treeBlockF 800 832 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_26 : treeBlockF 832 864 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_27 : treeBlockF 864 896 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_28 : treeBlockF 896 928 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_29 : treeBlockF 928 960 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_30 : treeBlockF 960 992 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_35 : treeBlockF 1120 1138 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nj_36_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_6 (fun _ h1 h2 => treeBlockF_at nb_36_7 h1 h2)
theorem nj_36_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_7 (fun _ h1 h2 => treeBlockF_at nb_36_8 h1 h2)
theorem nj_36_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_8 (fun _ h1 h2 => treeBlockF_at nb_36_9 h1 h2)
theorem nj_36_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_9 (fun _ h1 h2 => treeBlockF_at nb_36_10 h1 h2)
theorem nj_36_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_10 (fun _ h1 h2 => treeBlockF_at nb_36_11 h1 h2)
theorem nj_36_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_11 (fun _ h1 h2 => treeBlockF_at nb_36_12 h1 h2)
theorem nj_36_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_12 (fun _ h1 h2 => treeBlockF_at nb_36_13 h1 h2)
theorem nj_36_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_13 (fun _ h1 h2 => treeBlockF_at nb_36_14 h1 h2)
theorem nj_36_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_14 (fun _ h1 h2 => treeBlockF_at nb_36_15 h1 h2)
theorem nj_36_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_15 (fun _ h1 h2 => treeBlockF_at nb_36_16 h1 h2)
theorem nj_36_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_16 (fun _ h1 h2 => treeBlockF_at nb_36_17 h1 h2)
theorem nj_36_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_17 (fun _ h1 h2 => treeBlockF_at nb_36_18 h1 h2)
theorem nj_36_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_18 (fun _ h1 h2 => treeBlockF_at nb_36_19 h1 h2)
theorem nj_36_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_19 (fun _ h1 h2 => treeBlockF_at nb_36_20 h1 h2)
theorem nj_36_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_20 (fun _ h1 h2 => treeBlockF_at nb_36_21 h1 h2)
theorem nj_36_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_21 (fun _ h1 h2 => treeBlockF_at nb_36_22 h1 h2)
theorem nj_36_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_22 (fun _ h1 h2 => treeBlockF_at nb_36_23 h1 h2)
theorem nj_36_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_23 (fun _ h1 h2 => treeBlockF_at nb_36_24 h1 h2)
theorem nj_36_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_24 (fun _ h1 h2 => treeBlockF_at nb_36_25 h1 h2)
theorem nj_36_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_25 (fun _ h1 h2 => treeBlockF_at nb_36_26 h1 h2)
theorem nj_36_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_26 (fun _ h1 h2 => treeBlockF_at nb_36_27 h1 h2)
theorem nj_36_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_27 (fun _ h1 h2 => treeBlockF_at nb_36_28 h1 h2)
theorem nj_36_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_28 (fun _ h1 h2 => treeBlockF_at nb_36_29 h1 h2)
theorem nj_36_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_29 (fun _ h1 h2 => treeBlockF_at nb_36_30 h1 h2)
theorem nj_36_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_30 (fun _ h1 h2 => treeBlockF_at nb_36_31 h1 h2)
theorem nj_36_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_31 (fun _ h1 h2 => treeBlockF_at nb_36_32 h1 h2)
theorem nj_36_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_32 (fun _ h1 h2 => treeBlockF_at nb_36_33 h1 h2)
theorem nj_36_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_33 (fun _ h1 h2 => treeBlockF_at nb_36_34 h1 h2)
theorem nj_36_35 : ∀ i, 0 ≤ i → i < 1138 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_34 (fun _ h1 h2 => treeBlockF_at nb_36_35 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 1138 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1138 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_35
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def g_37 : Nat := 0x1777777f1f7f7fff
def ep_37 : Nat := 0x808088000006008000060800060000800600080060000080e08080012222220102020001444444010404000
theorem epk_37 : ep_37 = edgePack fullMask g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 9, g_27), (m_28, s_28, 9, g_28), (m_34, s_34, 9, g_34), (m_29, s_29, 8, g_29), (m_36, s_36, 8, g_36), (m_31, s_31, 7, g_31), (m_30, s_30, 6, g_30), (m_35, s_35, 8, g_35), (m_33, s_33, 7, g_33), (m_32, s_32, 6, g_32), (m_21, s_21, 7, g_21), (m_16, s_16, 5, g_16), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_28
  · exact lb_34
  · exact lb_29
  · exact lb_36
  · exact lb_31
  · exact lb_30
  · exact lb_35
  · exact lb_33
  · exact lb_32
  · exact lb_21
  · exact lb_16
  · exact lb_4
  · exact lb_6
theorem sub_37 : ∀ b ∈ bds_37, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x5b9ffb02e350df2837ccc77f91de3143f20a3cbd6fb74ac6dadd199f7b0263590e8a2bed28f921a6f3b8f8685d8b4391336a1fcd436b1c5b64094450aff2083b8006000001 0x1ade0d6b06b38358c18de0c6b06338318c38be1c5b0e2b8714c16de0b6b05b502d9c16cc0b630daf86d6c36b41b570dab06d4c769e0b4b1da38ed0c14de0a6e0535829a814ce0a6605318298834be1a5e0d2d8696834ae1a560d2986948749e3a4e1d258e928748e3a461d218e908747e3a3e251d928e894723a371d1b0e8cc74643a311d18025bc12d6096a04b38259812c6195f0cad8656832ae19560ca98e53c7296394a1ca38e5187286493f249f124ec927239372499924c8926249302497924b8925a086f0435821a810ce086604318617c30b6185a0c2b8615830a6284f14258a11c5086283f141d8a0dc5066282f14168a0ac5052282714128a08c5042281f140d8a064502e28131408835bc1ad60d6706b1831bc18d60c6706318717c38b61c570e2982dbc16d60b6a05b382d9816c61b5f0dad86d6836ae1b560da98ed3c769c3b4d1da396d1476863b420537829b814d60a6a05338299814c60a620d2f8697834b61a5a0d2b8695834a61a521d238e918b48a3a3f1d1f0e8f412de096b04b38258c32be195b0cab8654c729e394b1ca38e50cb27e593b789c964dcb26659312c97924b4b25689292c93ec494b24659210437821ac10d4086704330218c30be185b0c2d0615c30ac185314278a12c508e2843141f8a0f450762837141a8a0cc505e282d14158a0a4504e282514118a084503e281b140b8a04c1ade0d6b06b38358c18de0c6e0635831a818ce0c6606318318838be1c5e0e2d8716838ae1c560e298714816de0b6b05b502d9c16cc0b630daf86d6c36b41b570dab06d4c769e3b4d1da58ed24768e3b451da18ed0414de0a6b05350299c14cc0a630d2f8696c34b41a570d2b0694c749e3a4d2d25a292894923a471d230e91474883a431d208e8fc74760a371d19825bc12d6096704b18657c32b619570ca99a51cd28c69451c9f8e4ec727439371c9b0e4cc725e692b3495224a4d24e69262c91a248410de086b04350219c10cc08630c2f8616c30b418570c2b0614c509e284d14258a124508e284514218a104507e283b141b8a0cc505e282b14138a08c503e281b140b8a04c1ade0d6b06b38358c18de0c6e0635831a818ce0c6606318318838be1c5e0e2d8716838ae1c560e298714816de0b6b05b502d9c16cc0b630daf86d6c36b41b570dab06d4c769e5b4e1da6829bc14d60a6a05338299814c61a5f0d2d8696834ae1a560d298e93c749c3a4d1d1f8e8f874765a391d198e8c87462096f04b58259c12c6195f0cad8655c32a6c94fc8a69a52c9292694748a2b250d1282393f1c9d8e4dc7266592f3495b84a4d24e59233890821bc10d6086a04338219810c6185f0c2d8616830ae18560c298a13d509c284d54260a12c5092284714228a10c5084284114200a0fc5076283714198a0bc505a282b14138a0945046281f140d8a05c50260d6f06b58359c1ac60c6f06358319c18c61c5f0e2d8715c38a60b6f05b702dac16d40b6705b302d8c16c41b5f0daf06d6c36b41b570dab06d4c36a43b4f1da70ed2c76943b471da30ed0c76840a6f0535829a814ce0a6605318697c34b61a5a0d2b8695834a63a4f1d258e928748e3a461d21928fc947c4a3d04b7825ac12d4096704b30258c32be195b0cad0655c32ac19531ca78252c728e3943249f924f8927a393b1c9c8e4dc726a39331c990e4c47260492f2497124ac92523927249192488924249200437821ac10d4086704330218c30be185b0c2d0615c30ac185314278a12c508e2843141f8a0f450762839141b8a0d45066283114178a0ac5052282714118a084503e281b140b8a04c1ade0d6b06b38358c18de0c6b06338318c38be1c5b0e2b8714c16de0b6b05b382d8c36be1b5b0dab86d4c769e3b4b1da38ed0c14de0a6b05350299c14cc0a630d2f8696c34b41a570d2b0694c749e3a4e1d268e91cf48a3a431d21228fe447c8a3b451ba28cd1464096f04b7025ac12d4096704b30258c12c4195f0caf0656c32b419570cab0654c32a439471ca31e514f27e593e3c9d924e8f26f71363c99964c8725e392e1c96821bc10d6086a04338219810c6185f0c2d8616830ae18560c298a13c5096284714218a0fc5076283714198a0bc505a282b14138a0945046281f140e8a06c50322817140a8a04c50220d6f06b58359c1ac60c6f0635831a818ce0c6606318717c38b61c5a0e2b8715838a60b6f05b702dac16d40b6705b302d8c16c41b5f0daf06d6c36b41b570dab06d4c36a43b4f1da70ed2c76943b471da30ed0c76840a6f05358299c14c61a5f0d2d8695c34a63a4f1d258e928748e3a461d219a8dcd46c6a3504b7825ac12d4096704b30258c32be195b0cad0655c32ac19531ca78e52c128e39431c9f8e4f4b276593a249c8e4dc726c39351c9a0e4cc7262592f2c97264b47256692734929648cb244086f0435821a810ce086604318617c30b6185a0c2b8615830a6284f14258a11c5086283f141e8a0ec50722837141a8a0cc5062282f14158a09c5046281f140d8a05c50260d6f06b58359c1ac60c6f0637031ac18d40c6706330318c18c41c5f0e2f0716c38b41c570e2b0714c38a40b6f05b582da816ce0b6605b186d7c36b61b5a0dab86d5836a63b4f3da70ed3414de0a6b05338298c34be1a5b0d2b8694db49f524d4d2592925348e92456d2196904747e3a3b1d1b8e8cc12de096b04b50259c12cc09630caf8656c32b419570cab0654c729e394e1ca68e4fc727c393b3c9c8e4cc726439314c97c44b91256992744919848810de086b04350219c10cc08630c2f8616c30b418570c2b0614c509ea84e1426aa1305096284914238a1145086284214208a100507e283b141b8a0cc505e282b14138a08c503e281d140d8a05c502a281306b7835ac1ace0d630637831b818d60c6a06338319818c60c620e2f8717838b61c5a0e2b8715838a61c5205b782dac16d40b6705b302d8c36be1b5b0dad06d5c36ac1b531da792d38769a0a6f0535829a814ce0a6605318697c34b61a5a0d2b8695834a63a4f1d269692cb4923a471d228e90c74823a3f1d1d968e4746e3a331d18825bc12d6096704b18657c32b619570ca98e53c729a394b1ca4a651cd28a39431ca08e4fc727a393b1c9ba64d47266092f2495924a4924e49232490821bc10d6086a04338219810c6185f0c2d8616830ae18560c298a13c509a284b14248a11c508a284314208a0fc50762839141b8a0cc5062282f14158a09c5046281f140d8a05c50260d6f06b58359c1ac60c6f06358319c18c61c5f0e2d8715c38a60b6f05b582da816ce0b6605b186d7c36b61b5a0dab86d5836a63b4f1da58ed1c76860a6f0535829a814ce0a6605318697c34b61a5a0d2b8695834a63a4f1d270e92c748e3a431d21128fcb47c4a3d04b7825ac12ce09630caf8656c32ae19531ca38e518f28a393f249d924e8926e493624999249c924c79250437821ac10d4086704330218c30be185b0c2d0615c30ac185314278a12c508e2843141f8a0ec506e283314178a0b45056282714128a08c503e281b140b8a04c1ade0d6b06b38358c18de0c6b06338318c38be1c5b0e2b8714c16de0b6b05b502d9c16cc0b630daf86d6c36b41b570dab06d4c769e7b4e1da6829bc14d60a6a05338299814c61a5f0d2d8696834ae1a560d299693d349c5a4d1d259291c948a4a4325210e8fc74763a371d19825bc12d6096a04b38259812c6195f0cad8656832ae19560ca98e53c729c394d1ca60e52c928e49451ca18e508727e393e1c9e8e4f072763937249a8e4cc7264492f2c97124b410de086b04350219c10cc08630c2f8616c30b418570c2b0614c509e984e14258a11c50862842141f8a0ec506e283314178a0ac504e2823140f8a07450362817140a8a04c1ade0d6b06b38358c18de0c6b06338318c38be1c5b0e2b8714c16de0b6b05b502d9c16cc0b630daf86d6c36b41b570dab06d4c769e5b4b2da38ed0c14de0a6e0535829a814ce0a6605318298834be1a5e0d2d8696834ae1a560d2986948749e3a4e252592928948f32461d218e908947e5a3e251e825bc12d6096704b18657c32b619570ca98e53d1297214a4ca3c45187286493b249d124e4926e49362499924c4924e49266092821bc10d6086a04338219810c6185f0c2d8616830ae18560c298a13c5096284714218a0fc5076283714198a0bc505a282b14148a09c504a282314108a07c503628171409835bc1ad60d6706b1831bc18d60c6706318717c38b61c570e2982dbc16d60b6705b186d7c36b61b570da98ed1c768c5b450537829ac14d40a6705330298c34be1a5b0d2d0695c34ac1a531d278e92c748e3a43251f928f474764a37251a928cc12de096b04b50259c12cc09630caf8656c32b419570cab0654c729e394e1ca58e51c72863942249b964d8926a492f2c97124b410de086b04350219c10cc08630c2f8616c30b418570c2b0614c509e284b14238a10c507e283b141b8a0cc505e282b14138a08c503e281d140d8a05c502a281306b7835ac1ace0d630637831ac18ce0c630e2f8716c38ae1c5305b782dac16d40b6705b302d8c36be1b5b0dad06d5c36ac1b531da796d38769a0a6f0535829a814ce0a6605318697c34b61a5a0d2b8695834a66a4f35272293474964a4725229290c94843a3f1d1d8e8dc7466096f04b5825a812ce096604b18657c32b6195a0cab8655832a6394f1ca70e5347298394b24a392514728639421c9f8e4f8727a393c1c9d8e4dc926a39331c99124bcb25c492d0437821ac10d4086704330218c30be185b0c2d0615c30ac185314279a1385096284714218a108507e283b141b8a0cc505e282b14138a08c503e281d140d8a05c502a281306b7835ac1ace0d630637831b818d60c6a06338319818c60c620e2f8717838b61c5a0e2b8715838a61c5205b782dac16d40b6705b302d8c36be1b5b0dad06d5c36ac1b531da792d38769a0a6f05358299c14c61a5f0d2d8695c34a63a4f1d268e92c74926a4735228e90c74823a3f1d1e8e8ec746e6a351d19825bc12d6096a04b38259812c6195f0cad8656832ae19560ca98e53c729a594b2ca48e51c728a39431ca08e4fc727679391c9b8e4cc7262492f2497024ac924e49232491021bc10d6086a04338219810c6185f0c2d8616830ae18560c298a13c509a284b14248a11c508a284314208a0fc50762839141b8a0cc5062282f14158a09c5046281f140d8a05c50260d6f06b58359c1ac60c6f06358319c18c61c5f0e2d8715c38a60b6f05b702dac16d40b6705b302d8c16c41b5f0daf06d6c36b41b570dab06d4c36a43b4f1da71ad2d76946b4735a30ed0c76840a6f0535829a814ce0a6605318697c34b61a5a0d2b8695834a63a4f2d259691c74860a3f051f028f412de096b04b50259c12cc09630caf8656c32b419570cab0654c729e894b44a38e50c927e493e249e924bc925c092b04949248c924449212490021bc10d6086a04338219810c6185f0c2d8616830ae18560c298a13c5096284714218a0fc507a283b141c8a0dc506a283314188a0bc5056282714118a07c503628171409835bc1ad60d6706b1831bc18d60c6706318717c38b61c570e2982dbc16d60b6705b186d7c36b61b570da98ed3cb696f34a35a3b8d1876860a6f0535829a814ce0a6605318697c34b61a5a0d2b8695834a63a4f4525a291c74864a3f251f128f4946e4a352519928c812de096e04b5825a812ce096604b18258832be195e0cad8656832ae19560ca986548729e394e24a592528928ed1461ca18e508926ec136249a924bcb25c492d0437821ac10d4086704330218c30be185b0c2d0615c30ac185314278a12c508e2843141f8a0ec506e283314178a0ac504e2823140f8a07450362819140b8a0545026281106b7835ac1ace0d630637831ac18ce0c630e2f8716c38ae1c5305b782dac16d40b6705b302d8c36be1b5b0dad06d5c36ac1b531da78ed3476963b4735a28ed0c14de0a6e0535829a814ce0a6605318298834be1a5e0d2d8696834ae1a560d2986948748e3a4635228e8fc747c4a3b251d0e8dc746c3a331d19025bc12d6096a04b38259812c6195f0cad8656832ae19560ca98e53c729a394b1ca3a65147286493f249f124ec927209372c99964c9126251302497924b4725639291c938e494724639210437821ac10d4086704330218c30be185b0c2d0615c30ac185314278a12c508e2843141f8a0ec506e283314178a0b45056282914138a09450462821140f8a06c502e281306b7835ac1ace0d630637831b818d60c6a06338319818c60c620e2f8717838b61c5a0e2b8715838a61c5205b782dac16d40b6705b302d8c36be1b5b0dad06d5c36ac1b531da79ad38769a0a6f0535829a814ce0a6605318697c34b61a5a0d2b8695834a66a4f35271a934747e3a3b1d1b8e8cc12de096b04b50259c12cc09630caf8656c32b419570cab0654cd29e694e4ca68e4fc727639371c99924bc925c492b24948249cb246592244909048010de086b04350219c10cc08630c2f8616c30b418570c2b0614c509e684e1426aa1305096284914238a1145086284214208a100507e283b141b8a0cc505e282b14138a08c503e281b140b8a04c1ade0d6b06b38358c18de0c6b06338318c38be1c5b0e2b8714c16de0b6e05b582da816ce0b6605b182d8836be1b5e0dad86d6836ae1b560da986d48769e3b4e5da5a8d28d68e93461da18ed0814de0a6b05350299c14cc0a630d2f8696c34b41a570d2b0694c749e5a4b35238e90c947e4a3e251e825bc12d6096a04b38259812c6195f0cad8656832ae19560ca98e53d129699471ca1924fc927c493d2497924b8925649292c9196489124231200437821ac10d4086704330218c30be185b0c2d0615c30ac185314278a12c508e2843141f8a0f450762839141b8a0d45066283114178a0ac504e2823140f8a06c502e281306b7835ac1ace0d630637831ac18ce0c630e2f8716c38ae1c5305b782dac16d40b6705b302d8c36be1b5b0dad06d5c36ac1b531da796d38769a0a6f05358299c14c61a5f0d2d8695c34a68a4f45269292c94946a4735232291484883a431d1f8e8ec74743a371d1b0e8cc12de096b04b50259c12cc09630caf8656c32b419570cab0654cb29ec94e2ca68e4fc727c393b1c9b8e4cc7264492f2497124b410de086b04350219c10cc08630c2f8616c30b418570c2b0614c509ea84e14258a11c50862842141f8a0ec506e283314178a0ac504e2823140f8a07450362817140a8a04c1ade0d6b06b38358c18de0c6b06338318c38be1c5b0e2b8714c16de0b6b05b502d9c16cc0b630daf86d6c36b41b570dab06d4c769e7b4e1da6829bc14d60a6705318697c34b61a570d299693cb49a4a4b25251691d348c5a4521220e90c747e3a3b1d1d0e8dc746c3a3304b7825ac12d4096704b30258c32be195b0cad0655c32ac19532ca7b6538b29a393f1c9f0e4ec726e39331c99124bc925c492d0437821ac10d4086704330218c30be185b0c2d0615c30ac18531427aa1385096284714218a108507e283b141b8a0cc505e282b14138a08c503e281d140d8a05c502a2813062f8316c18ae0c5305af82d6c16ae0b530da786d2c368e1b43052f8296c14ae0a530d278692c348e1a431d1b8e8d8d46a095f04ad8256812ae095604a98653c3296194a0ca3865183286393f1c9e8e4ec726e59351c99924bc925a392b1c938e4947246085f042d8216810ae085604298613c3096184a0c23861183086283f141d8a0dc5066282f14158a09c5046281f140d8a05c50260c5f062d8315c18a60b5f05ad82d5c16a61b4f0da586d1c36860a5f052d8296814ae0a5605298693c34961a4a0d238691834863a3f351f0e8f412be095b04ad0255c12ac09530ca78652c329419470ca30650cb27e693e2c9e8e4bc725639271c918217c10b6085a042b8215810a6184f0c2586128308e18460c218a0fcd07c283b141b8a0cc5064282f14158a09c5046281f140d8a05c50260c5f062d8315c18a60b5f05ad82d5c16a61b4f0da586d1c36860a5f052d8295c14a61a4f0d258691c34863a3f5d1d948e8d46e42361d198257c12b6095a04ab8255812a6194f0ca586528328e19460ca18e4fcb27659371c99924bc925c492d042f8216c10b40857042b0214c309e184b0c250611c308c1843141f8a0ec506e283314178a0ac504e2823140f8a06c502e281306b7835ac1ace0d630637831b818d60c6a06338319818c60c620e2f8717838b61c5a0e2b8715838a61c5205b782dac16d40b6705b302d8c36be1b5b0dad06d5c36ac1b531da796d38769a0a6f05358299c14c61a5f0d2d8695c34a63a4f1d269292c94923a471d228e90c74823a3f1d1d968e4746e3a331d18825bc12d6096704b18657c32b619570ca98e53c729a494b24a48e51c728a39431ca08e4fc727679391c9b8e4cc7262492f24959649c1246086f0435821a810ce086604318617c30b6185a0c2b8615830a6284f54270a1355098284b14248a11c508a284314210a1045080283f141e8a0ec506e283514198a0bc5056282714118a07c503628171409835bc1ad60d6706b1831bc18d60c6706318717c38b61c570e2982dbc16d60b6705b186d7c36b61b570da98ed3cb6965b4a2da39cd1876860a6f05358299c14c61a5f0d2d8695c34a63a4f4525a2929148e62461d21928fc947a4a3b251d168dcb46c8a35191a025bc12dc096b04b50259c12cc096304b10657c32bc195b0cad0655c32ac19530ca90e53c729c594b2ca51651c428c39431ca1124fc927c493d2497924b8925a086f0435821a810ce086604318617c30b6185a0c2b8615830a6284f14258a11c5086283f141d8a0dc5066282f14158a09c5046281f140e8a06c50322817140a8a04c50220c5f062d8315c18a60b5f05ad82d5c16a61b4f0da586d1c36860a5f052d8295c14a61a4f0d258691c34863a3fd11de08dc7466095f04ad8255c12a6194f0ca58651c3286393fb09dd04dc7267012f5895a049c2246085f042d8216810ae085604298613c3096184a0c23861183086283f141d8a0dc5066282f14158a09c5046281f140d8a05c5026003f 19 524287 7 127 11 2047 17 131071
def f_37 : Nat → Nat × Nat := unpackForestF 0xda4a18ef2a68637ba6c14eeb2685378c8d152a2a3052f6694cd198a331360a569d293a30527168c291891d123614682518291803f 5 10
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 fullMask g_37 ep_37 28 bds_37 (dagTraceF fullMask rootStock 10 f_37) (cur_37 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37 : treeBlockF 0 28 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 28 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 28 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := fun _ h1 h2 => treeBlockF_at nb_37 h1 h2
theorem lb_37 : LowerBin fullMask rootStock g_37 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def wg : List Gate := [⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [14, 9]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3901261952 * 2 ^ 32 + 3766517760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3901261952 * 2 ^ 32 + 3766517760)) (12 - 1) := by
  rw [show canon fullMask (3901261952 * 2 ^ 32 + 3766517760) = g_37 by decide]
  exact lb_37

end PEqualNP.Outside.L_meta_93384

theorem PEqualNP.Outside.L_meta_93384 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901261952 * 2 ^ 32 + 3766517760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901261952 * 2 ^ 32 + 3766517760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_93384.table2_from_lowerBin (3901261952 * 2 ^ 32 + 3766517760) 12 PEqualNP.Outside.L_meta_93384.root_lb PEqualNP.Outside.L_meta_93384.wg 17 rfl PEqualNP.Outside.L_meta_93384.wfits PEqualNP.Outside.L_meta_93384.weval
