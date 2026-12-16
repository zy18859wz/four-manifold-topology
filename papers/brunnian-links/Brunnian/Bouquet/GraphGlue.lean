module

public import Brunnian.Bouquet.Graph

/-!
# Gluing maps and homotopies on interval attachments

The product of the compact attaching space with a parameter and the
finitely many parameterized intervals cover the target product by closed
sets. This works when the two endpoints of an interval coincide.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.Graph
open Set Function unitInterval

variable {ι X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Graph ι X Y)

def line (i : ι) : Path (G.incl (G.src i)) (G.incl (G.dst i)) :=
  ⟨G.arc i,G.lo i,G.hi i⟩

theorem glue_values (f : X → Z) (p : ι → I → Z)
    (a : ∀ i, p i 0 = f (G.src i)) (b : ∀ i, p i 1 = f (G.dst i)) (y : Y) :
    ∃ z : Z, (∀ x, G.incl x = y → z = f x) ∧ (∀ i t, G.arc i t = y → z = p i t) := by
  by_cases m : y ∈ range G.incl
  · obtain ⟨x,rfl⟩ := m
    refine ⟨f x,fun x' h => congrArg f (G.inj h).symm,?_⟩
    intro i t h
    by_cases l : t = 0
    · subst t
      rw [a,G.inj ((G.lo i).symm.trans h)]
    by_cases r : t = 1
    · subst t
      rw [b,G.inj ((G.hi i).symm.trans h)]
    exact (G.away i t l r ⟨x,h.symm⟩).elim
  obtain ⟨i,t,rfl⟩ := (G.cover y).resolve_left m
  have l : t ≠ 0 := fun e => m (by rw [e, G.lo]; exact mem_range_self _)
  have r : t ≠ 1 := fun e => m (by rw [e, G.hi]; exact mem_range_self _)
  refine ⟨p i t,fun x h => (m ⟨x,h⟩).elim,?_⟩
  intro j s h
  have u : s ≠ 0 := fun e => m ⟨_,((G.lo j).symm.trans (e ▸ h))⟩
  have v : s ≠ 1 := fun e => m ⟨_,((G.hi j).symm.trans (e ▸ h))⟩
  obtain ⟨rfl,rfl⟩ := G.unique j i s t u v l r h
  rfl

variable [TopologicalSpace Z] [Finite ι] [CompactSpace X] [T2Space Y]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]

theorem glue_continuous (k : T × Y → Z)
    (u : Continuous fun r : T × X => k (r.1,G.incl r.2))
    (v : ∀ i, Continuous fun r : T × I => k (r.1,G.arc i r.2)) : Continuous k := by
  apply continuous_iff_isClosed.mpr
  intro S hs
  let F (r : T × X) := (r.1,G.incl r.2)
  let P (i : ι) (r : T × I) := (r.1,G.arc i r.2)
  have e : k ⁻¹' S = F '' ((k ∘ F) ⁻¹' S) ∪ ⋃ i, P i '' ((k ∘ P i) ⁻¹' S) := by
    ext r
    constructor
    · intro h
      rcases r with ⟨t,y⟩
      rcases G.cover y with ⟨x,rfl⟩|⟨i,s,rfl⟩
      · exact Or.inl ⟨(t,x),h,rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i,(t,s),h,rfl⟩)
    · rintro (⟨a,ha,rfl⟩|h)
      · exact ha
      obtain ⟨i,b,hb,rfl⟩ := mem_iUnion.mp h
      exact hb
  have cf : Continuous F := continuous_fst.prodMk (G.incl.continuous.comp continuous_snd)
  have cp (i) : Continuous (P i) :=
    continuous_fst.prodMk ((G.arc i).continuous.comp continuous_snd)
  rw [e]
  exact ((hs.preimage u).isCompact.image cf).isClosed.union
    (isClosed_iUnion_of_finite fun i => ((hs.preimage (v i)).isCompact.image (cp i)).isClosed)

theorem family (f : C(T × X,Z)) (p : ι → C(T × I,Z))
    (a : ∀ i t, p i (t,0) = f (t,G.src i)) (b : ∀ i t, p i (t,1) = f (t,G.dst i)) :
    ∃ k : C(T × Y,Z), (∀ t x, k (t,G.incl x) = f (t,x)) ∧
      ∀ i t s, k (t,G.arc i s) = p i (t,s) := by
  choose k hk using fun t y => G.glue_values (fun x => f (t,x)) (fun i s => p i (t,s))
    (fun i => a i t) (fun i => b i t) y
  have u (t) (x) : k t (G.incl x) = f (t,x) := (hk _ _).1 x rfl
  have v (i) (t s) : k t (G.arc i s) = p i (t,s) := (hk _ _).2 i s rfl
  refine ⟨⟨fun r => k r.1 r.2,G.glue_continuous _ ?_ ?_⟩,u,v⟩
  · simp only [u]
    exact f.continuous
  · intro i
    simp only [v]
    exact (p i).continuous

theorem extend (f : C(X,Z)) (p : ∀ i, Path (f (G.src i)) (f (G.dst i))) :
    ∃ k : C(Y,Z), (∀ x, k (G.incl x) = f x) ∧ ∀ i t, k (G.arc i t) = p i t := by
  obtain ⟨k,u,v⟩ := G.family (T := Unit) (f.comp ContinuousMap.snd)
    (fun i => (p i).toContinuousMap.comp ContinuousMap.snd)
    (fun i _ => (p i).source) (fun i _ => (p i).target)
  exact ⟨⟨fun y => k ((),y),k.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    u (),fun i => v i ()⟩

theorem homotopy (f : C(Y,Y)) (hf : ∀ x, f (G.incl x) = G.incl x)
    (p : ∀ i, Path (G.incl (G.src i)) (G.incl (G.dst i)))
    (e : ∀ i t, f (G.arc i t) = p i t)
    (h : ∀ i, (p i).Homotopic (G.line i)) :
    f.Homotopic (ContinuousMap.id Y) := by
  let F (i) := (h i).some
  obtain ⟨k,u,v⟩ := G.family (T := I) (G.incl.comp ContinuousMap.snd)
    (fun i => (F i).toHomotopy.toContinuousMap)
    (fun i t => Path.Homotopy.source (F i) t) (fun i t => Path.Homotopy.target (F i) t)
  refine ⟨⟨k,?_,?_⟩⟩
  · intro y
    rcases G.cover y with ⟨x,rfl⟩|⟨i,t,rfl⟩
    · exact (u 0 x).trans (hf x).symm
    exact (v i 0 t).trans (((F i).apply_zero t).trans (e i t).symm)
  · intro y
    rcases G.cover y with ⟨x,rfl⟩|⟨i,t,rfl⟩
    · exact u 1 x
    exact (v i 1 t).trans ((F i).apply_one t)

end Brunnian.Bouquet.Graph
