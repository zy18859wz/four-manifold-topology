module

public import Brunnian.DiskProduct.Projection

/-!
# Testing an inclusion on compact subsets

To prove a subspace inclusion is bijective on π₁, it suffices to have
the same property on a system of smaller pairs that contains every
compact subset of the larger pair. No nestedness or openness is needed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function unitInterval FundamentalGroup CategoryTheory

variable {X : Type} [TopologicalSpace X] {A B W : Set X}

def restrictLoop {x : A} (p : Path x x) (hx : x.val ∈ W) (h : ∀ t, (p t).val ∈ W) :
    Path (⟨x.val,hx⟩ : W) (⟨x.val,hx⟩ : W) :=
  ⟨⟨fun t => ⟨_,h t⟩,p.continuous.subtype_val.subtype_mk _⟩,
    Subtype.ext (congrArg (fun z : A => z.val) p.source),Subtype.ext (congrArg (fun z : A => z.val) p.target)⟩

theorem compact_test (sub : A ⊆ B)
    (small : ∀ K ⊆ B, IsCompact K → ∃ (U V : Set X) (j : U ⊆ V),
      U ⊆ A ∧ V ⊆ B ∧ K ∩ A ⊆ U ∧ K ⊆ V ∧
      ∀ y, Bijective (map (ContinuousMap.inclusion j) y))
    (x : A) : Bijective (map (ContinuousMap.inclusion sub) x) := by
  let i := ContinuousMap.inclusion sub
  constructor
  · intro f g e
    obtain ⟨p,rfl⟩ := represent f
    obtain ⟨q,rfl⟩ := represent g
    have h : (p.map i.continuous).Homotopic (q.map i.continuous) :=
      Path.Homotopic.Quotient.eq.mp (congrArg toPath e)
    obtain ⟨F⟩ := h
    let K := range (fun t => (F t).val)
    obtain ⟨U,V,j,ua,_,ku,kv,b⟩ := small K
      (range_subset_iff.mpr fun t => (F t).property) (isCompact_range F.continuous.subtype_val)
    have a (t) : (p t).val ∈ U :=
      ku ⟨⟨(0,t),congrArg (fun z : B => z.val) (F.apply_zero t)⟩,(p t).property⟩
    have c (t) : (q t).val ∈ U :=
      ku ⟨⟨(1,t),congrArg (fun z : B => z.val) (F.apply_one t)⟩,(q t).property⟩
    have xu : x.val ∈ U := by simpa only [p.source] using a 0
    let P := restrictLoop p xu a
    let Q := restrictLoop q xu c
    let J := ContinuousMap.inclusion j
    have k : (P.map J.continuous).Homotopic (Q.map J.continuous) := by
      let r (t : I × I) : V := ⟨_,kv (mem_range_self t)⟩
      exact ⟨⟨⟨⟨r,F.continuous.subtype_val.subtype_mk _⟩,
        fun t => Subtype.ext (congrArg (fun z : B => z.val) (F.apply_zero t)),
        fun t => Subtype.ext (congrArg (fun z : B => z.val) (F.apply_one t))⟩,
        fun t _ ht => Subtype.ext (congrArg (fun z : B => z.val)
          (ContinuousMap.HomotopyRel.eq_fst F t ht))⟩⟩
    have z : cls P = cls Q := (b _).1 (End.ext (Path.Homotopic.Quotient.eq.mpr k))
    exact congrArg (map (ContinuousMap.inclusion ua) ⟨_,xu⟩) z
  · intro g
    obtain ⟨p,rfl⟩ := represent g
    let K := range (fun t => (p t).val)
    obtain ⟨U,V,j,ua,vb,ku,kv,b⟩ := small K
      (range_subset_iff.mpr fun t => (p t).property) (isCompact_range p.continuous.subtype_val)
    have xu : x.val ∈ U := ku ⟨⟨0,congrArg Subtype.val p.source⟩,x.property⟩
    let y : U := ⟨_,xu⟩
    let P := restrictLoop p (j xu) fun t => kv (mem_range_self t)
    obtain ⟨a,ha⟩ := (b y).2 (cls P)
    refine ⟨map (ContinuousMap.inclusion ua) y a,?_⟩
    obtain ⟨q,rfl⟩ := represent a
    exact congrArg (map (ContinuousMap.inclusion vb) (ContinuousMap.inclusion j y)) ha

end Brunnian.DiskProduct
