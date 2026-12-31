namespace Private9
variable {W A B T Y : Type}

/-- A deterministic update may inspect both notebooks and the entire transcript to date. -/
def transcript (a : W → A) (b : W → B) (start : T)
    (step : Nat → A → B → T → T) : Nat → W → T
  | 0, _ => start
  | n+1, w => step n (a w) (b w) (transcript a b start step n w)

theorem equalLog (a : W → A) (b : W → B) (start : T)
    (step : Nat → A → B → T → T) (u v : W)
    (ha : a u = a v) (hb : b u = b v) (n : Nat) :
    transcript a b start step n u = transcript a b start step n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step n (a u) (b u) _ = step n (a v) (b v) _
    rw [ha, hb, ih]

theorem blocked (a : W → A) (b : W → B) (accept : W → Y → Prop)
    (u v : W) (ha : a u = a v) (hb : b u = b v)
    (apart : ∀ y, accept u y → accept v y → False)
    (start : T) (step : Nat → A → B → T → T) (n : Nat)
    (out : A → B → T → Y) :
    ¬ ∀ w, accept w (out (a w) (b w) (transcript a b start step n w)) := by
  intro ok
  have h := ok u
  rw [ha, hb, equalLog a b start step u v ha hb n] at h
  exact apart _ h (ok v)

example (a : W → A) (b : W → B) (D : W → Y → Prop) (u v : W)
    (ha : a u = a v) (hb : b u = b v) (h : ∀ y, D u y → D v y → False)
    (t : T) (f : Nat → A → B → T → T) (n : Nat) (g : A → B → T → Y) :
    ¬ ∀ w, D w (g (a w) (b w) (transcript a b t f n w)) :=
  blocked a b D u v ha hb h t f n g

#print axioms Private9.equalLog
#print axioms Private9.blocked
end Private9
