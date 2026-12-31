import Std
namespace Rank8
abbrev Group := List Nat
abbrev Data := Nat → Int

def fac : Nat → Nat
| 0 => 1
| n+1 => fac n * (n+1)

theorem splitDigit {t f : Nat} (k : Nat) (h : t < f) :
 (t + f*k) / f = k ∧ (t + f*k) % f = t := by
 rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h,
     Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.zero_add]
 exact ⟨rfl,rfl⟩

theorem bound {t f k n : Nat} (h : t < f) (j : k < n) : t + f*k < f*n := by
 have a := Nat.mul_le_mul_left f j
 rw [Nat.mul_succ] at a
 omega

def rank (g : Group) : Group → Nat
| [] => 0
| i::s => rank (g.erase i) s + fac s.length * g.idxOf i

def loop (g : Group) (a : Nat) : Group → Nat
| [] => a
| i::s => loop (g.erase i) (a*g.length + g.idxOf i) s

def unrank : Nat → Group → Nat → Group
| 0, _, _ => []
| n+1, g, r =>
 let i := g[r / fac n]?.getD 0
 i :: unrank n (g.erase i) (r % fac n)

theorem step {i : Nat} {s g : Group} (h : (i::s).Perm g) :
  i ∈ g ∧ s.Perm (g.erase i) := by
 have hi := h.mem_iff.mp (List.mem_cons_self ..)
 exact ⟨hi, (h.trans (List.perm_cons_erase hi)).cons_inv⟩

theorem loop_rank {s g : Group} (h : s.Perm g) (a : Nat) :
 loop g a s = rank g s + fac s.length * a := by
 induction s generalizing g a with
 | nil => simp [loop,rank,fac]
 | cons i s ih =>
   rw [loop,ih (step h).2,rank,← h.length_eq,List.length_cons,fac,Nat.mul_add,
       Nat.mul_comm a, ← Nat.mul_assoc]
   omega

theorem inverse {s g : Group} (h : s.Perm g) :
 rank g s < fac s.length ∧ unrank s.length g (rank g s) = s := by
 induction s generalizing g with
 | nil => simp [rank,fac,unrank]
 | cons i s ih =>
   obtain ⟨hi,hp⟩ := step h
   obtain ⟨ht,inv⟩ := ih hp
   have hj := List.idxOf_lt_length_iff.mpr hi
   have he := List.getElem?_eq_getElem hj
   rw [List.getElem_idxOf hj] at he
   obtain ⟨a,b⟩ := splitDigit (g.idxOf i) ht
   constructor
   · rw [rank,List.length_cons,fac]
     rw [← h.length_eq,List.length_cons] at hj
     exact bound ht hj
   · simp only [List.length_cons,unrank,rank,a,b,he,Option.getD_some,inv]

def cmp (p : Data) (i j : Nat) := decide (p i < p j ∨ (p i = p j ∧ i ≤ j))
def sorted (p : Data) (g : Group) := g.mergeSort (cmp p)

theorem perm (p : Data) (g : Group) : (sorted p g).Perm g := List.mergeSort_perm .. 

def pack (p : Data) : List Group → Nat
| [] => 0
| g::gs => rank g (sorted p g) + fac g.length * pack p gs

def cap : List Group → Nat
| [] => 1
| g::gs => fac g.length * cap gs

def unpack : List Group → Nat → List Group
| [], _ => []
| g::gs, r => unrank g.length g (r % fac g.length) :: unpack gs (r / fac g.length)

theorem packed (p : Data) (gs : List Group) :
 pack p gs < cap gs ∧ unpack gs (pack p gs) = gs.map (sorted p) := by
 induction gs with
 | nil => simp [pack,cap,unpack]
 | cons g gs ih =>
   have h := perm p g
   have x := inverse h
   rw [h.length_eq] at x
   obtain ⟨a,b⟩ := splitDigit (pack p gs) x.1
   exact ⟨bound x.1 ih.1, by simp only [pack,unpack,a,b,x.2,ih.2,List.map_cons]⟩

theorem pop_at_index (g : Group) (i : Nat) : g.eraseIdx (g.idxOf i) = g.erase i := by
 induction g with
 | nil => rfl
 | cons x xs ih =>
   by_cases hx : x = i
   · simp [hx]
   · simp [List.idxOf_cons,show (x == i) = false by simp [hx],ih]

def octets : Nat → Nat → List Nat
| 0, _ => []
| w+1,r => (r % 256) :: octets w (r/256)
def read : List Nat → Nat
| [] => 0
| b::bs => b + 256 * read bs

theorem bytes (w r : Nat) (h : r < 256^w) : read (octets w r) = r := by
 induction w generalizing r with
 | zero => simp at h; simp [octets,read,h]
 | succ w ih =>
   rw [Nat.pow_succ] at h
   rw [octets,read,ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr h),Nat.mod_add_div]

def encode (p : Data) (gs : List Group) (w : Nat) :=
 (octets w (pack p gs.reverse)).reverse

def restore (gs : List Group) (raw : List Nat) :=
 (unpack gs.reverse (read raw.reverse)).reverse.flatten

theorem serial (p : Data) (gs : List Group) (w : Nat) (hw : cap gs.reverse ≤ 256^w) :
 restore gs (encode p gs w) = (gs.map (sorted p)).flatten := by
 have h := packed p gs.reverse
 simp [restore,encode,bytes w _ (Nat.lt_of_lt_of_le h.1 hw),h.2]

theorem ordered (p : Data) (g : Group) :
 (sorted p g).Pairwise (fun a b => cmp p a b = true) := by
 apply List.pairwise_mergeSort
 · intro a b c
   simp [cmp]
   omega
 · intro a b
   simp [cmp]
   omega

theorem forward (p : Data) (gs : List Group) (w : Nat) (hw : cap gs.reverse ≤ 256^w)
 (d : Int) (hd : 0 < d)
 (hg : gs.Pairwise (fun g h => ∀ a ∈ g, ∀ b ∈ h, p a / d < p b / d))
 (i j : Nat) (hij : i < j) (hi : i ∈ gs.flatten) (hj : j ∈ gs.flatten) :
 (restore gs (encode p gs w)).idxOf i < (restore gs (encode p gs w)).idxOf j ↔
 0 ≤ p j - p i := by
 rw [serial p gs w hw]
 let l := (gs.map (sorted p)).flatten
 have hl : l.Pairwise (fun a b => cmp p a b = true) := by
   apply List.pairwise_flatten.mpr
   constructor
   · intro g h
     obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
     exact ordered p g
   · apply List.pairwise_map.mpr
     apply hg.imp
     intro g h gh a ha b hb
     have hlt := gh a ((perm p g).mem_iff.mp ha) b ((perm p h).mem_iff.mp hb)
     have hp : p a < p b := by
       apply Classical.byContradiction
       intro h
       have := Int.ediv_le_ediv hd (show p b ≤ p a by omega)
       omega
     simp [cmp,hp]
 have hm (a : Nat) (ha : a ∈ gs.flatten) : l.idxOf a < l.length := by
   obtain ⟨g,hg,ha⟩ := List.mem_flatten.mp ha
   exact List.idxOf_lt_length_iff.mpr (List.mem_flatten.mpr
     ⟨_,List.mem_map_of_mem hg,(perm p g).mem_iff.mpr ha⟩)
 have ai := hm i hi
 have aj := hm j hj
 have cmpAt := List.pairwise_iff_getElem.mp hl
 change l.idxOf i < l.idxOf j ↔ _
 constructor
 · intro h
   have t := cmpAt _ _ ai aj h
   rw [List.getElem_idxOf ai,List.getElem_idxOf aj] at t
   simp [cmp] at t
   omega
 · intro hp
   by_cases h : l.idxOf j < l.idxOf i
   · have t := cmpAt _ _ aj ai h
     rw [List.getElem_idxOf aj,List.getElem_idxOf ai] at t
     simp [cmp] at t
     omega
   · have ne : l.idxOf i ≠ l.idxOf j := by
       intro he
       have z := congrArg (fun n => l[n]?) he
       simp only [List.getElem?_eq_getElem ai,List.getElem?_eq_getElem aj,
         List.getElem_idxOf ai,List.getElem_idxOf aj,Option.some.injEq] at z
       omega
     omega

def addGroup (p : Data) (a : Nat) (g : Group) :=
 a * fac g.length + loop g 0 (sorted p g)

theorem fold (p : Data) (gs : List Group) :
 gs.reverse.foldl (addGroup p) 0 = pack p gs := by
 induction gs with
 | nil => rfl
 | cons g gs ih =>
   rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,addGroup,
       loop_rank (perm p g),Nat.mul_zero,Nat.add_zero,pack,Nat.mul_comm,Nat.add_comm]

theorem byteShape (w r : Nat) : (octets w r).length = w ∧ ∀ b ∈ octets w r, b < 256 := by
 induction w generalizing r with
 | zero => simp [octets]
 | succ w ih =>
   obtain ⟨h,j⟩ := ih (r/256)
   simp [octets,h,Nat.mod_lt r (by decide : 0 < 256)]
   exact j

def neg (i : Nat) : Int := if i = 2 then -2 else -3

theorem negativeTest :
  let l := restore [[0,1,2]] (encode neg [[0,1,2]] 1)
  neg 0 / 4 = neg 1 / 4 ∧ neg 1 / 4 = neg 2 / 4 ∧
  l.idxOf 0 < l.idxOf 1 ∧ l.idxOf 1 < l.idxOf 2 ∧
  ¬ ([1,0,2] : List Nat).idxOf 0 < ([1,0,2] : List Nat).idxOf 1 := by
  have h := forward neg [[0,1,2]] 1 (by decide) 4 (by decide) (by simp)
  exact ⟨by decide, by decide, (h 0 1 (by decide) (by simp) (by simp)).mpr (by decide),
    (h 1 2 (by decide) (by simp) (by simp)).mpr (by decide),by decide⟩

#print axioms pop_at_index
#print axioms loop_rank
#print axioms inverse
#print axioms fold
#print axioms packed
#print axioms byteShape
#print axioms serial
#print axioms forward
#print axioms negativeTest
end Rank8
