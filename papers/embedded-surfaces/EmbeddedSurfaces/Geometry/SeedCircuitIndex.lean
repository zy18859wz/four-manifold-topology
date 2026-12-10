import EmbeddedSurfaces.Geometry.SeedArcFibers
/-! Number the edges of each *actual* perimeter component consecutively. -/
namespace EmbeddedSurfaces.Geometry.Seed.CircuitIndex
open PageOrder ArcFibers
abbrev Color (g : ℕ) := Fin (1+g%2)
def special (g i : ℕ) : Bool := decide (g%2=1 ∧ i+1=2*g)
def color (g : ℕ) (i : Index g) : Color g :=
  if h : g%2=1 ∧ i.val+1=2*g then ⟨1,by omega⟩ else 0
def rank (g : ℕ) (i : Index g) := if special g i then 0 else if i.val=2*g then count g else visit g i
def length (g : ℕ) (c : Color g) := if c.val=0 then count g+1 else 1

theorem positive (g : ℕ) (c : Color g) : 0<length g c := by unfold length; split <;> omega
private theorem rank_bounds {g i : ℕ} (h : i≤2*g) (m : ¬(g%2=1 ∧ i+1=2*g)) (k : i≠2*g) : visit g i < count g := by
  unfold visit count; split <;> omega

theorem bound (g : ℕ) (i : Index g) : rank g i < length g (color g i) := by
  have I:=i.isLt
  by_cases h : g%2=1 ∧ i.val+1=2*g
  · simp [rank,length,color,special,h]
  · by_cases k : i.val=2*g
    · simp [rank,length,color,special,h,k,count]
    · simpa [rank,length,color,special,h,k] using (rank_bounds (by omega) h k).trans (Nat.lt_succ_self _)

def unrank (g : ℕ) (c : Color g) (n : Fin (length g c)) : Index g :=
  ⟨if c.val=0 then if n.val=count g then 2*g else visit g n else 2*g-1,by
    have cn:=n.isLt
    unfold length at cn
    split_ifs at * <;> try omega
    exact (visit_lt (by omega : n.val<count g)).trans (by omega)⟩

private theorem undo {g i : ℕ} (h : i<count g) : visit g (visit g i)=i := by
  unfold visit; split_ifs <;> omega

theorem decode (g : ℕ) (i : Index g) : unrank g (color g i) ⟨rank g i,bound g i⟩=i := by
  apply Fin.ext; have hi:=i.isLt
  by_cases h : g%2=1 ∧ i.val+1=2*g
  · simp [unrank,color,h]; omega
  by_cases z : i.val=2*g
  · simp [unrank,color,h,rank,special,z]
  have v := rank_bounds (by omega) h z
  have u:=undo (g:=g) (i:=i.val) (by unfold count; omega)
  simp [unrank,color,h,rank,special,z,v.ne,u]

theorem encode (g : ℕ) (c : Color g) (n : Fin (length g c)) :
    color g (unrank g c n)=c ∧ rank g (unrank g c n)=n.val := by
  have cn:=c.isLt; have nt:=n.isLt
  by_cases h : c.val=0
  · have hn : n.val<count g+1 := by simpa [length,h] using nt
    by_cases z : n.val=count g
    · have ne : ¬(g%2=1 ∧ 2*g+1=2*g) := by omega
      simp [unrank,h,z,color,rank,special,ne,Fin.ext_iff]
    have sm : n.val<count g := by omega
    have IL := visit_lt sm
    have notex : ¬(g%2=1 ∧ visit g n.val+1=2*g) := by
      have := (covers IL).mp ⟨n.val,sm,rfl⟩; omega
    have B := rank_bounds IL.le notex IL.ne
    simp [unrank,h,z,color,rank,special,notex,IL.ne,undo sm,Fin.ext_iff]
  · have g1 : g%2=1 := by omega
    have C : c.val=1 := by omega
    have nv : n.val=0 := by
      have : n.val<1 := by simpa [length,h] using nt
      omega
    have spec : g%2=1 ∧ 2*g-1+1=2*g := by omega
    simp [unrank,h,color,rank,special,spec,C,nv,Fin.ext_iff]

theorem next_step (g : ℕ) (i : Index g) :
    color g (next g i)=color g i ∧
    rank g (next g i) = if rank g i+1=length g (color g i) then 0 else rank g i+1 := by
  have I:=i.isLt
  by_cases h : g%2=1 ∧ i.val+1=2*g
  · have sm : i.val<2*g := by omega
    have eqn : mate g i.val+1=i.val := by unfold mate; split_ifs <;> omega
    simp [next,sm,eqn,color,rank,special,h,length,Fin.ext_iff]
  by_cases z : i.val=2*g
  · have no : ¬(g%2=1 ∧ 0+1=2*g) := by omega
    by_cases zero : g=0
    · subst g; have i0 : i=0 := Fin.ext (by change i.val=0; omega)
      subst i; decide
    · simp [next,z,rank,color,length,special,show ¬(g%2=1 ∧ 2*g+1=2*g) by omega,no,zero,first,Fin.ext_iff]
  have sm : i.val<2*g := by omega
  let n := visit g i.val
  have nlt : n<count g := rank_bounds sm.le h z
  have inv : visit g n=i.val := undo (by unfold count; omega)
  by_cases l : n+1=count g
  · have E := last l
    rw [inv] at E
    have ne : ¬(g%2=1 ∧ 2*g+1=2*g) := by omega
    simp [next,sm,E,rank,color,length,special,h,ne,z,Fin.ext_iff,show visit g i.val+1=count g from l]
  · have N : n+1<count g := by omega
    have E:=advance N
    rw [inv] at E
    have small := visit_lt N
    have ne : ¬(g%2=1 ∧ visit g (n+1)+1=2*g) := by have := (covers small).mp ⟨n+1,N,rfl⟩; omega
    have stop : visit g i.val≠count g := nlt.ne
    simp [next,sm,E,rank,color,length,special,h,ne,z,small.ne,undo N,stop,Fin.ext_iff,n]

end EmbeddedSurfaces.Geometry.Seed.CircuitIndex
#print axioms EmbeddedSurfaces.Geometry.Seed.CircuitIndex.next_step
