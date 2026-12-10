import EmbeddedSurfaces.Surface.FillEssential
import Mathlib.Data.List.FinRange

/-! The ordered filling chain on the oriented polynomial seed. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Labels
variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

def ordered : List (CurveClass Σ₀) := List.ofFn (label o)

theorem filling (hg : 2≤g) :
    (ordered o).length=2*g ∧ (ordered o).Nodup ∧ (ordered o).IsChain (MeetOnce Σ₀) ∧
    (∀ d∈ordered o, Nonseparating Σ₀ d) ∧
    (∀ k, IsClosedEmbedding (curve k) ∧ ¬(curve (g:=g) k).Nullhomotopic) ∧
    (∀ (k l : Fin (2*g)), k.val+1<l.val → MeetIn Σ₀ (label o k) (label o l) 0) ∧
    Nonempty (complement g ≃ₜ Plane) := by
  refine ⟨List.length_ofFn,List.nodup_ofFn.mpr (distinct o hg),?_,?_,fun k => ⟨embedded k,essential k⟩,fun _ _ h => meet_zero o h,
    ⟨complementPlane (by omega)⟩⟩
  · unfold ordered
    rw [List.isChain_iff_getElem]
    simp only [List.length_ofFn,List.getElem_ofFn]
    exact fun _ _ => meet_once o rfl
  · intro d hd
    obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hd
    exact nonseparating_label o k

theorem extension (hg : 2≤g) (detect : DualDetection Σ₀)
    (finite : (stabilizer Σ₀ (ordered o) : Set (MappingClass Σ₀)).Finite) :
    ∃ tail, let D:=ordered o ++ tail
      D.Nodup ∧ D.IsChain (MeetOnce Σ₀) ∧ (∀ d∈D, Nonseparating Σ₀ d) ∧ stabilizer Σ₀ D=⊥ := by
  obtain ⟨len,nodup,chain,nonsep,_⟩:=filling o hg
  have ne : ordered o≠[] := by intro e; rw [e] at len; simp at len; omega
  have eqn:=List.dropLast_append_getLast ne
  rw [←eqn] at nodup chain nonsep finite ⊢
  exact complete Σ₀ detect _ _ nodup chain nonsep finite

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.filling
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.extension
