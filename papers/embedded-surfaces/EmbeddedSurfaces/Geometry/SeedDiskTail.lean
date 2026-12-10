import EmbeddedSurfaces.Geometry.RimTailMark
import EmbeddedSurfaces.Geometry.SeedDiskTransport

/-! A positive chart at the straight end of the last actual replacement
yields a meridian together with a proved whisker to its overlap mark. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.DiskTail
open Rim Rim.Cutoff Rim.DisjointMeridian RimIncidence DiskHistory OAI.AlgebraicTopology.VanKampen

def Represents {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (f : S → X)
    (o : Orientation 2 S) (v : Orientation 4 X) (a : (x : OpenComplement f) × Loops _ x) : Prop :=
  ∃ (y : OpenComplement f) (q : Path a.1 y) (γ : Path y y),
    IsPositiveMeridian f o v γ.toContinuousMap ∧ atStart q (toLoop (.mk γ)) = a.2

private def same {S X : Type} [TopologicalSpace X] {f h : S → X} (e : f = h) :
    OpenComplement f ≃ₜ OpenComplement h := Homeomorph.setCongr (congrArg (fun k : S → X => (Set.range k)ᶜ) e)

private theorem move {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f h : S → X}
    (e : f = h) (o : Orientation 2 S) (v : Orientation 4 X) (x : OpenComplement f) (m : Loops _ x)
    (hp : Represents f o v ⟨x,m⟩) :
    Represents h o v ⟨same e x,loopEquiv (same e).toHomotopyEquiv x m⟩ := by
  subst h
  have he : loopEquiv (same (rfl : f=f)).toHomotopyEquiv x m = m := by
    apply toPathClass_injective
    change (toPathClass m).map _ = _
    generalize toPathClass m = z
    induction z using Path.Homotopic.Quotient.ind with | mk p => rfl
  change Represents f o v ⟨x,loopEquiv (same (rfl : f=f)).toHomotopyEquiv x m⟩
  rw [he]; exact hp

variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin g → LongArc)
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) (s : ∀ i, Cutoff (arcs i))
variable (l : List (Fin g)) (hl : l.Nodup) (i : Fin g) (hi : i ∉ l)
local notation "C" => next p L arcs o v l hl i hi
local instance : PathConnectedSpace ((C).outside (arcs i) (s i).radius) := outsideConnected _ _
local instance : PathConnectedSpace (SliceExterior (arcs i)) := (arcs i).complement_pathConnected

def stageMark := let u := DiskTransport.toNextStage p L arcs o v l hl i hi
                 let x := ((s i).localPoint C).val
                 (⟨u x,loopEquiv u.toHomotopyEquiv x (newMeridian C (s i))⟩ :
                   (z : OpenComplement (stage p L arcs (l++[i]))) × Loops _ z)

theorem stageRepresents (hs : PositiveChart o ((s i).tailSurfaceChart C)) (hx : PositiveChart v ((s i).tailAmbientChart C)) :
    Represents (stage p L arcs (l++[i])) o v (stageMark p L arcs o v s l hl i hi) := by
  exact move (next_map p L arcs o v l hl i hi) o v _ (newMeridian C (s i)) ⟨_,tailTrack C (s i),tailPath C (s i),tailPath_positive C (s i) hs hx,tail_based C (s i)⟩
private theorem nonemptyIds (hg : 0 < g) : List.finRange g ≠ [] := by
  intro h; have := congrArg List.length h; simp at this; omega
abbrev lastIndex (hg : 0 < g) := (List.finRange g).getLast (nonemptyIds hg)
abbrev earlier (g : ℕ) := (List.finRange g).dropLast
private theorem ordered (hg : 0 < g) : earlier g ++ [lastIndex hg] = List.finRange g := List.dropLast_concat_getLast _
private theorem uniqueList (hg : 0 < g) : (earlier g ++ [lastIndex hg]).Nodup := (ordered hg).symm ▸ List.nodup_finRange g
private theorem nodupEarlier (hg : 0 < g) : (earlier g).Nodup := (List.nodup_append.mp (uniqueList hg)).1
private theorem lastFresh (hg : 0 < g) : lastIndex hg ∉ earlier g :=
  (List.nodup_cons.mp (List.nodup_append_comm.mp (uniqueList hg))).1
abbrev lastBlock (hg : 0 < g) := next p L arcs o v (earlier g) (nodupEarlier hg) (lastIndex hg) (lastFresh hg)

private def overList {l m : List (Fin g)} (e : l=m)
    (a : (x : OpenComplement (stage p L arcs l)) × Loops _ x) :
    (x : OpenComplement (stage p L arcs m)) × Loops _ x := e ▸ a
private theorem representsOverList {l m : List (Fin g)} (e : l=m)
    (a : (x : OpenComplement (stage p L arcs l)) × Loops _ x)
    (h : Represents (stage p L arcs l) o v a) :
    Represents (stage p L arcs m) o v (overList p L arcs e a) := by subst m; exact h

def lastMark (hg : 0 < g) := overList p L arcs (ordered hg)
  (stageMark p L arcs o v s (earlier g) (nodupEarlier hg) (lastIndex hg) (lastFresh hg))

theorem lastRepresents (hg : 0 < g)
    (hs : PositiveChart o ((s (lastIndex hg)).tailSurfaceChart (lastBlock p L arcs o v hg)))
    (hx : PositiveChart v ((s (lastIndex hg)).tailAmbientChart (lastBlock p L arcs o v hg))) :
    Represents (preliminary p L arcs) o v (lastMark p L arcs o v s hg) :=
  representsOverList p L arcs o v (ordered hg) _ (stageRepresents p L arcs o v s _ _ _ _ hs hx)

end EmbeddedSurfaces.Geometry.Seed.DiskTail
