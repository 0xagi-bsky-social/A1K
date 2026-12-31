import Std
namespace N9
variable {W A B : Type}
def safe (d : W → A → Prop) (s : W → Prop) (a : A) : Prop :=
 (∃ w, s w) ∧ ∀ w, s w → d w a
def can (d : W → A → Prop) (s : W → Prop) := ∃ a, safe d s a
def fibre (s : W → Prop) (key : W → B) (v : B) := fun w => s w ∧ key w = v
def useful (d : W → A → Prop) (s : W → Prop) (key : W → B) :=
 ¬ can d s ∧ ∃ w, s w ∧ can d (fibre s key (key w))
theorem inherited {d : W → A → Prop} {s : W → Prop} (key : W → B)
 (w : W) (hw : s w) (h : can d s) : can d (fibre s key (key w)) := by
 obtain ⟨a,_,ha⟩ := h
 exact ⟨a, ⟨w, hw, rfl⟩, fun v hv => ha v hv.1⟩
theorem rightCost {d : W → A → Prop} {s : W → Prop} (key : W → B)
 (buy : Prop) (w : W) (hw : s w) (gate : useful d s key → buy) :
 (can d s ∨ (buy ∧ can d (fibre s key (key w)))) ↔
 can d (fibre s key (key w)) := by
 constructor
 · rintro (hs|⟨_,hf⟩)
   · exact inherited key w hw hs
   exact hf
 · intro hf
   by_cases hs : can d s
   · exact Or.inl hs
   exact Or.inr ⟨gate ⟨hs,w,hw,hf⟩,hf⟩
theorem necessary {d : W → A → Prop} {s : W → Prop} (key : W → B)
 (buy : Prop) (preserve : ∀ w, s w → can d (fibre s key (key w)) → (can d s ∨ buy)) :
 useful d s key → buy := by
 rintro ⟨no,w,hw,hf⟩
 exact (preserve w hw hf).resolve_left no
theorem equivalent {d : W → A → Prop} {s : W → Prop} {C : Type}
 (key : W → B) (alt : W → C)
 (same : ∀ w v, s w → s v → (key v = key w ↔ alt v = alt w)) :
 useful d s key ↔ useful d s alt := by
 have eq (w : W) (hw : s w) : fibre s key (key w) = fibre s alt (alt w) := by
  funext v
  exact propext ⟨fun h => ⟨h.1,(same w v hw h.1).mp h.2⟩,
   fun h => ⟨h.1,(same w v hw h.1).mpr h.2⟩⟩
 constructor
 · rintro ⟨hn,w,hw,h⟩
   exact ⟨hn,w,hw,eq w hw ▸ h⟩
 · rintro ⟨hn,w,hw,h⟩
   exact ⟨hn,w,hw,(eq w hw).symm ▸ h⟩
theorem bound (p q i j : Int) (d : Int) (hd : 0 < d)
 (a : p = i*d + p%d) (b : q = j*d + q%d) :
 -d < (q-p) - (j-i)*d ∧ (q-p) - (j-i)*d < d := by
 have hp := Int.emod_nonneg p (Int.ne_of_gt hd)
 have hq := Int.emod_nonneg q (Int.ne_of_gt hd)
 have lp := Int.emod_lt_of_pos p hd
 have lq := Int.emod_lt_of_pos q hd
 rw [Int.sub_mul]
 omega
#print axioms inherited
#print axioms rightCost
#print axioms necessary
#print axioms equivalent
#print axioms bound
end N9
