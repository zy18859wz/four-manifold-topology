module

public import Brunnian.Realization.Transport
public import Brunnian.Background.Disks
public import Brunnian.Basis.Derived

/-! # Realization on the double of a four-dimensional one-handlebody -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Morse KnotUnits

/-- The boundary inclusion and the orientation-preserving form of
Laudenbach–Poénaru, Lemma 2, pp. 339–340. The orientation test is on
a full-dimensional ball. No marking of that ball is required. The
orientation can be chosen because the standard one-handlebody also
admits reflection in one transverse coordinate fixing the spine. -/
structure OneHandlebodyGroups : Prop where
  boundary : ∀ {A : Four} {s : ℕ}, 0 < s → OneBody A 1 s →
    ∃ (D : Body 3) (i : Emb D A), D.pts = bd4 A.pts ∧ i.f = id ∧ Bijective i.π
  realize : ∀ {A : Four} {s : ℕ}, 0 < s → OneBody A 1 s → ∀ α : A.π ≃* A.π,
    ∃ f a, IsDiff f A.pts A.pts ∧ Induces A A f α.toMonoidHom ∧
      IsEmb a (disk 4) (int4 A.pts) ∧ Disks.SameSign 4 A.pts (f ∘ a) a

namespace Realization
variable {X A B : Four} {s : ℕ}

theorem left_iso (p : ExcisionInputs) (t : OneHandlebodyGroups) (h : Split X A B)
    (v : 0 < s) (k : OneBody B 1 s) :
    ∃ l : Emb A X, l.f = id ∧ Bijective l.π := by
  obtain ⟨D,i,hd,hi,bi⟩ := t.boundary v k
  have r : Split X B A := ⟨h.closed,h.compact₂,h.compact₁,(union_comm _ _).trans h.cover,
    (inter_comm _ _).trans (h.overlap.trans h.common),h.common.symm⟩
  let j := Emb.incl B X (fun _ hx => h.cover.le (Or.inr hx))
  have m : MapsTo j.f B.pts (int4 X.pts) := by
    rw [Basis.closed_int h.closed]
    exact j.emb.maps
  have e : A.pts = X.pts \ j.f '' int4 B.pts := by
    change A.pts = X.pts \ id '' int4 B.pts
    rw [image_id,r.outside]
  obtain ⟨_,l,_,hl,b,_⟩ := exterior_generator p j h.compact₂ m e i hd hi bi
  exact ⟨l,hl,b⟩

/-- Correct the parametrization of a disk without changing the induced
automorphism, including the choice of basing. -/
theorem on_handlebody (t : OneHandlebodyGroups) (D : Disks.Parametrized)
    (v : 0 < s) (k : OneBody A 1 s) (α : A.π ≃* A.π) :
    ∃ f a, IsDiff f A.pts A.pts ∧ Induces A A f α.toMonoidHom ∧
      IsEmb a (disk 4) (int4 A.pts) ∧ EqOn f id (a '' disk 4) := by
  obtain ⟨f,a,hf,r,ha,sign⟩ := t.realize v k α
  have fa := (hf.on_inside 4).toIsEmb.comp ha
  obtain ⟨C,_,_,H,g⟩ := Disks.ordered (X := A) D (by decide)
    (Disks.system_one fa) (Disks.system_one ha) (fun _ => sign)
  refine ⟨H.last ∘ f,a,(H.diff sdiff_subset).comp hf,?_,ha,?_⟩
  · exact (H.induces_id sdiff_subset).comp r
  · rintro _ ⟨x,hx,rfl⟩
    exact g () hx

/-- Extend the diffeomorphism from the lower half to the entire double,
retaining a parametrized disk in the interior of that half. -/
theorem on_double (t : OneHandlebodyGroups) (D : Disks.Parametrized)
    (p : ExcisionInputs) (r : RelativePaste) (m : MorseInputs)
    (v : 0 < s) (h : IsJ s X) (α : X.π ≃* X.π) :
    ∃ f a, IsDiff f X.pts X.pts ∧ Induces X X f α.toMonoidHom ∧
      IsEmb a (disk 4) (int4 X.pts) ∧ EqOn f id (a '' disk 4) := by
  obtain ⟨o,F,k⟩ := of_j m h
  obtain ⟨A,B,d,u,w⟩ := split_at_two m.toCutInputs h.1 o k
  obtain ⟨l,hl,bl⟩ := left_iso p t d v w
  obtain ⟨f,a,hf,ind,ha,fix⟩ := on_handlebody t D v u (pull (l.equiv bl) α)
  obtain ⟨g,hg,eq⟩ := extend_half r d d hf (.refl _) (m.extend w)
  have ha' : IsEmb a (disk 4) (int4 X.pts) := by
    rw [Basis.closed_int h.1]
    exact (Basis.into_region ha).restrict Subset.rfl (fun _ hx =>
      d.cover.le (Or.inl ((Basis.into_region ha).maps hx)))
  refine ⟨g,a,hg,Induces.extend_square l bl.2 ind hg.toIsEmb ?_ (pull_commutes (l.equiv bl) α),ha',?_⟩
  · rw [hl,comp_id,id_comp]
    exact eq
  · exact (eq.mono (Basis.into_region ha).maps.image_subset).trans fix

end Realization
end Brunnian
