module

public import Brunnian.Disk.Enlarge

/-!
# Installing the same change of coordinates in disjoint disk tubes

An installed region agrees with a prescribed model inside each tube and
keeps the whole exterior of the closed tubes. An installed map acts in
those coordinates and is the identity outside the tubes.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Fibers Branched

variable {ι : Type} {L : ι → Region} {u : ι → V → V} {A B : Region}
    {f g : V → V} {x : V} {r : ℝ}

def installed (u : ι → V → V) (A : Region) := (plus \ locus u block) ∪ locus u A

def act (u : ι → V → V) (f : V → V) (y : V) : V := by
  classical
  exact if h : ∃ z : ι × V, z.2 ∈ block ∧ u z.1 z.2 = y then
    u h.choose.1 (f h.choose.2) else y

def strip (r : ℝ) : Region := {x ∈ block | fstSq x ≤ r}

theorem compact_strip (r : ℝ) : IsCompact (strip r) :=
  compact_block.inter_right (isClosed_le first_sm.continuous continuous_const)

theorem installed_mono (u : ι → V → V) (h : A ⊆ B) : installed u A ⊆ installed u B :=
  union_subset_union Subset.rfl (iUnion_mono fun _ => image_mono h)

theorem installed_cases (hx : x ∈ installed u A) :
    x ∈ plus \ locus u block ∨ ∃ i, ∃ z ∈ A, u i z = x :=
  hx.imp_right mem_iUnion.mp

theorem installed_at (u : ι → V → V) (i : ι) (hx : x ∈ A) :
    u i x ∈ installed u A :=
  Or.inr (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)

theorem off (f : V → V) (hx : x ∉ locus u block) : act u f x = x := by
  unfold act
  rw [dite_eq_right]
  exact fun ⟨z,hz⟩ => hx (mem_iUnion.mpr ⟨z.1,z.2,hz⟩)

variable (h : DiskTubes L u)
include h

theorem unique_preimage {i j : ι} {y : V} (hx : x ∈ block) (hy : y ∈ block)
    (e : u i x = u j y) : i = j ∧ x = y := by
  by_cases a : i = j
  · subst j
    exact ⟨rfl,(h.emb i).inj hx hy e⟩
  · exact (disjoint_left.mp (h.disjoint a) ⟨x,hx,e⟩ ⟨y,hy,rfl⟩).elim

theorem at_tube (i : ι) (f : V → V) (hx : x ∈ block) : act u f (u i x) = u i (f x) := by
  have p : ∃ z : ι × V, z.2 ∈ block ∧ u z.1 z.2 = u i x := ⟨(i,x),hx,rfl⟩
  obtain ⟨a,b⟩ := unique_preimage h p.choose_spec.1 hx p.choose_spec.2
  rw [act,dite_eq_left p,a,b]

theorem at_installed (a : A ⊆ block) (i : ι) (hx : x ∈ block) :
    u i x ∈ installed u A ↔ x ∈ A := by
  refine ⟨fun y => ?_,installed_at _ _⟩
  rcases installed_cases y with b|⟨j,z,hz,e⟩
  · exact (b.2 (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)).elim
  exact (unique_preimage h (a hz) hx e).2 ▸ hz

theorem installed_sub (a : A ⊆ block) : installed u A ⊆ plus := by
  intro y hy
  rcases installed_cases hy with b|⟨i,z,hz,rfl⟩
  · exact b.1
  · exact (h.emb i).maps (a hz)

theorem installed_compl (a : A ⊆ block) :
    installed u (block \ A) = plus \ locus u A := by
  ext y
  by_cases q : y ∈ locus u block
  · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp q
    rw [at_installed h sdiff_subset i hx]
    have eq : u i x ∈ locus u A ↔ x ∈ A := by
      refine ⟨fun g => (at_installed h a i hx).mp (Or.inr g),?_⟩
      exact fun g => mem_iUnion.mpr ⟨i,x,g,rfl⟩
    exact and_congr (iff_of_true hx ((h.emb i).maps hx)) (not_congr eq.symm)
  exact ⟨fun p => ⟨installed_sub h sdiff_subset p,fun g =>
    q (iUnion_mono (fun _ => image_mono a) g)⟩,fun p => Or.inl ⟨p.1,q⟩⟩

theorem installed_maps (a : A ⊆ block) (m : MapsTo f A B) :
    MapsTo (act u f) (installed u A) (installed u B) := by
  intro y hy
  rcases installed_cases hy with b|⟨i,z,hz,rfl⟩
  · rw [off f b.2]; exact Or.inl b
  · rw [at_tube h i _ (a hz)]; exact installed_at _ _ (m hz)

theorem installed_left (a : A ⊆ block) (m : MapsTo f A block) (l : LeftInvOn g f A) :
    LeftInvOn (act u g) (act u f) (installed u A) := by
  intro y hy
  rcases installed_cases hy with b|⟨i,z,hz,rfl⟩
  · rw [off f b.2,off g b.2]
  · rw [at_tube h i _ (a hz),at_tube h i _ (m hz),l hz]

theorem installed_fixed (a : A ⊆ block) (e : EqOn f id A) :
    EqOn (act u f) id (installed u A) := by
  intro y hy
  rcases installed_cases hy with b|⟨i,z,hz,rfl⟩
  · exact off f b.2
  · rw [at_tube h i _ (a hz),e hz]; rfl

theorem fixed_outside (a : A ⊆ block) (e : ∀ z ∈ A, r ≤ fstSq z → f z = z)
    (hx : x ∈ installed u A) (b : x ∉ locus u (strip r)) : act u f x = x := by
  rcases installed_cases hx with w|⟨i,z,hz,rfl⟩
  · exact off f w.2
  · rw [at_tube h i _ (a hz),e z hz (le_of_not_ge fun k =>
      b (mem_iUnion.mpr ⟨i,z,⟨a hz,k⟩,rfl⟩))]

theorem patches [Finite ι] (a : A ⊆ block) (hr : r < 1) (hx : x ∈ installed u A) :
    ∃ U : Region, IsOpen U ∧ x ∈ U ∧ (Disjoint U (locus u (strip r)) ∨
      ∃ (i : ι) (k : V → V), SmoothOn k (installed u A ∩ U) ∧
        MapsTo k (installed u A ∩ U) A ∧
        ∀ f, EqOn (act u f) (u i ∘ f ∘ k) (installed u A ∩ U)) := by
  by_cases b : x ∈ locus u (strip r)
  · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp b
    obtain ⟨O,ho,hzO,s⟩ := Puncture.normal_local h i
      (normal_iff.mpr ⟨hz.1,hz.2.trans_lt hr⟩)
    obtain ⟨k,hk,_,rk⟩ := (h.emb i).onto_image.inverse_exists
    have g : installed u A ∩ O ⊆ u i '' block := (inter_subset_inter (installed_sub h a)
      Subset.rfl).trans (s.trans (image_mono fun _ w => w.1))
    refine ⟨O,ho,hzO,Or.inr ⟨i,k,hk.smooth.mono g,?_,?_⟩⟩
    · intro y hy
      exact (at_installed h a i (hk.maps (g hy))).mp (by rw [rk (g hy)]; exact hy.1)
    · intro f y hy
      exact (congrArg (act u f) (rk (g hy)).symm).trans (at_tube h i f (hk.maps (g hy)))
  have c : IsCompact (locus u (strip r)) := isCompact_iUnion fun i =>
    (compact_strip r).image_of_continuousOn ((h.emb i).smooth.continuousOn.mono (fun _ a => a.1))
  exact ⟨_,c.isClosed.isOpen_compl,b,Or.inl disjoint_compl_left⟩

end Brunnian.Relative.Tube
