module

public import Brunnian.EdgeCover.Patches
public import Brunnian.EdgeCover.Arc

/-!
# Reading free letters on attached loops

The two-frame covering reads arbitrary prescribed group elements on
the attached loops based at one vertex. No presentation theorem for
the fundamental group of a graph is needed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.Graph
open Set Function Topology Filter unitInterval EdgeCover

variable {ι X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    (F : Graph ι X Y) (g : ι → G)

def edgeLabel (i : ι) (t : I) : G :=
  if t ≤ half ∨ t = 1 then 1 else g i

theorem with_labels :
    ∃ a : Y → G, (∀ x, a (F.incl x) = 1) ∧ ∀ i t, a (F.arc i t) = edgeLabel g i t := by
  have l (i : ι) : edgeLabel g i 0 = 1 := ite_eq_left (Or.inl zero_lt_half.le)
  have r (i : ι) : edgeLabel g i 1 = 1 := ite_eq_left (Or.inr rfl)
  choose a ha using F.glue_values (fun _ => 1) (edgeLabel g) l r
  exact ⟨a,fun x => (ha _).1 x rfl,fun i t => (ha _).2 i t rfl⟩

variable [Finite ι] [CompactSpace X] [T2Space Y]

theorem label_constant {a : Y → G} (h : ∀ i t, a (F.arc i t) = edgeLabel g i t)
    {y : Y} (hy : y ∈ F.midsᶜ) (hk : y ∈ (range F.incl)ᶜ) :
    ∀ᶠ z in 𝓝 y, a z = a y := by
  obtain ⟨i,t,rfl⟩ := (F.cover y).resolve_left hk
  have hl : t ≠ 0 := by
    rintro rfl
    exact hk ⟨_,(F.lo i).symm⟩
  have hr : t ≠ 1 := by
    rintro rfl
    exact hk ⟨_,(F.hi i).symm⟩
  have hm : t ≠ half := by rintro rfl; exact hy ⟨i,rfl⟩
  rw [h]
  rcases lt_or_gt_of_ne hm with u|u
  · have k : IsOpen (F.arc i '' Ioo 0 half) :=
      F.open_segment i isOpen_Ioo (fun c => lt_irrefl _ c.1)
        (fun c => half_lt_one.asymm c.2)
    have e : t ∈ Ioo 0 half := ⟨lt_of_le_of_ne (unitInterval.nonneg t) hl.symm,u⟩
    filter_upwards [k.mem_nhds (mem_image_of_mem _ e)] with z hz
    obtain ⟨s,hs,rfl⟩ := hz
    rw [h,edgeLabel,edgeLabel,ite_eq_left (Or.inl u.le),ite_eq_left (Or.inl hs.2.le)]
  · have k : IsOpen (F.arc i '' Ioo half 1) :=
      F.open_segment i isOpen_Ioo (fun c => zero_lt_half.asymm c.1)
        (fun c => lt_irrefl _ c.2)
    have e : t ∈ Ioo half 1 := ⟨u,lt_of_le_of_ne (unitInterval.le_one t) hr⟩
    filter_upwards [k.mem_nhds (mem_image_of_mem _ e)] with z hz
    obtain ⟨s,hs,rfl⟩ := hz
    simp [h,edgeLabel,hr,u.not_ge,hs.1.not_ge,hs.2.ne]

theorem labelled_cover : ∃ D : Charts Y G,
    D.B = (range F.incl)ᶜ ∧ ∀ i t, D.tag (F.arc i t) = edgeLabel g i t := by
  obtain ⟨a,u,v⟩ := F.with_labels g
  have k (y : Y) (h : y ∉ (range F.incl)ᶜ) : a y = 1 := by
    obtain ⟨x,rfl⟩ := not_not.mp h
    exact u x
  exact ⟨⟨F.midsᶜ,(range F.incl)ᶜ,F.open_first,F.open_second,F.patches_cover,
    a,k,fun _ => F.label_constant g v⟩,rfl,v⟩

theorem read_loops (x : X) (p : ι → Path (F.incl x) (F.incl x))
    (hp : ∀ i t, p i t = F.arc i t) :
    ∃ χ : FundamentalGroup Y (F.incl x) →* G,
      ∀ i, χ (FundamentalGroup.fromPath (.mk (p i))) = g i := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨D,b,l⟩ := F.labelled_cover g
  refine ⟨D.read (F.incl x),fun i => D.read_arc (p i) (g i) ?_ ?_ ?_ ?_⟩
  · rw [b]
    exact fun e => e (mem_range_self _)
  · intro t a c
    rw [hp,b]
    exact F.away _ _ a c
  · filter_upwards [gt_mem_nhds zero_lt_half] with t ht
    rw [hp,l,edgeLabel,ite_eq_left (Or.inl (le_of_lt ht))]
  · filter_upwards [lt_mem_nhds half_lt_one] with t ht
    intro ne
    have u : half < t := ht
    simp [hp,l,edgeLabel,u.not_ge,ne]

end Brunnian.Bouquet.Graph
