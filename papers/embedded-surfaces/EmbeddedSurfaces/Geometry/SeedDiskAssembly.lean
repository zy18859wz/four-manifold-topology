import EmbeddedSurfaces.Geometry.SeedDiskTransport
import EmbeddedSurfaces.Algebra.DiskIndex
import EmbeddedSurfaces.Geometry.SeedDiskInitialMark
import Mathlib.Data.List.Induction
import Mathlib.Algebra.Group.Conj

/-! Simultaneous basing of all unused disk meridians in the actual geometric disk history. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.DiskAssembly
open DiskHistory Rim RimIncidence Rim.DisjointMeridian OAI.AlgebraicTopology.VanKampen Amalgam
open scoped OAI.AlgebraicTopology.VanKampen

private theorem map_conj {A B : Type*} [Group A] [Group B] (f : A →* B) {x y : A}
    (h : IsConj x y) : IsConj (f x) (f y) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f g,by simpa only [map_mul,map_inv] using congrArg f hg⟩

private def move {X : Type*} [TopologicalSpace X] {x y : X} (b : Path x y) : Loops X y ≃* Loops X x :=
  { toFun := atStart b, invFun := atStart b.symm
    map_mul' := by intro a c; apply toPathClass_injective; simp [atStart,Path.Homotopic.Quotient.trans_assoc]
    left_inv := by intro a; apply toPathClass_injective; simp [atStart,Path.Homotopic.Quotient.trans_assoc]
    right_inv := by intro a; apply toPathClass_injective; simp [atStart,Path.Homotopic.Quotient.trans_assoc] }

private theorem move_trans {X : Type*} [TopologicalSpace X] {x y z : X} (a : Path x y) (b : Path y z) (m : Loops X z) :
    move a (atStart b m) = atStart (a.trans b) m := by
  apply toPathClass_injective
  simp [move,atStart,Path.Homotopic.Quotient.trans_assoc]

private theorem conjugate_paths {X : Type*} [TopologicalSpace X] {x y : X} (a b : Path x y) (m : Loops X y) :
    IsConj (atStart a m) (atStart b m) := by
  apply isConj_iff.mpr
  refine ⟨toLoop ((Path.Homotopic.Quotient.mk b) ▷ (Path.Homotopic.Quotient.mk a).symm),?_⟩
  apply toPathClass_injective
  simp [atStart,Path.Homotopic.Quotient.trans_assoc]

section Basing
variable {A : ClosedOriented 4} {F : SurfaceIn A} (ci cj : Coordinates F) {k n : LongArc}
  (s : Cutoff k) (t : Cutoff n) (D : Disjoint cj.block.target ci.block.target)
local instance : PathConnectedSpace (ci.outside k s.radius) := Cutoff.outsideConnected _ _
local instance : PathConnectedSpace (Cutoff.SliceExterior k) := k.complement_pathConnected
variable (b : Path (s.star ci).center (outsideCircle ci cj s t D 1))
private def oldPath : Path (Cutoff.oldTorus ci s (1,1)) (Cutoff.oldTorus cj t (1,1)) :=
  b.map (Cutoff.outsideIntoOld ci s).continuous
private def nextPath : Path (s.localPoint ci).val ((into (ci.outside k s.radius)) (outsideCircle ci cj s t D 1)) :=
  b.map (into (ci.outside k s.radius)).continuous
private def oldAt : Cutoff.OldGroup ci s := atStart (oldPath ci cj s t D b) (Cutoff.oldMeridian cj t)
private def newAt : Loops (OpenComplement (ci.replaceMap k)) (s.localPoint ci).val :=
  atStart (nextPath ci cj s t D b) (meridian ((into (ci.outside k s.radius)).comp (outsideCircle ci cj s t D)) 1)
private theorem marked_at (h : Cutoff.oldSlope ci s = 1) :
    Cutoff.diskGroup ci s h (newAt ci cj s t D b) =
      @left (Cutoff.OldGroup ci s) (Loops (Cutoff.SliceExterior k) (s.normalCircle 1)) Zc _ _ _
        (DiskReduction.first (Cutoff.oldEdge ci s)) (zpowersHom _ (meridian s.normalCircle 1)) (oldAt ci cj s t D b) :=
  diskGroup_meridian ci cj s t D b h
end Basing

variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
  (s : ∀ i, Cutoff (arcs i))
private abbrev X (l : List (Fin g)) := OpenComplement (stage p L arcs l)
abbrev knotGroup (i : Fin g) := Loops (Cutoff.SliceExterior (arcs i)) ((s i).normalCircle 1)
abbrev edgeMap (i : Fin g) : Zc →* knotGroup arcs s i := zpowersHom _ (meridian (s i).normalCircle 1)
variable (l : List (Fin g)) (hl : l.Nodup)
local notation "coords" => next p L arcs o v l hl
private def Coherent {H : Type} [Group H] {x : X p L arcs l} (e : Loops _ x ≃* H) (μ : H) : Prop :=
  ∀ (j : Fin g) (hj : j ∉ l) (b : Path x (Cutoff.oldTorus (coords j hj) (s j) (1,1))),
    IsConj (e (atStart b (Cutoff.oldMeridian (coords j hj) (s j)))) μ

variable (i : Fin g) (hi : i ∉ l)
local notation "C" => coords i hi
local notation "oldμ" => Cutoff.oldMeridian C (s i)
local notation "xyz" => Cutoff.localPoint (s i) C
local instance : PathConnectedSpace ((C).outside (arcs i) (s i).radius) := Cutoff.outsideConnected _ _
local instance : PathConnectedSpace (Cutoff.SliceExterior (arcs i)) := (arcs i).complement_pathConnected

private theorem align {H : Type} [Group H] {x : X p L arcs l} (μ : H) (e : Loops _ x ≃* H)
    (h : Coherent p L arcs o v s l hl e μ) :
    ∃ f : Cutoff.OldGroup C (s i) ≃* H, f oldμ = μ ∧ Coherent p L arcs o v s l hl f μ := by
  letI : PathConnectedSpace (X p L arcs l) := surfaceComplement_pathConnected (oriented p L arcs o v l hl)
  let b := PathConnectedSpace.somePath x (Cutoff.oldTorus C (s i) (1,1))
  obtain ⟨q,hq⟩ := isConj_iff.mp (h i hi b)
  let f := ((move b).trans e).trans (MulAut.conj q)
  refine ⟨f,hq,?_⟩
  intro j hj a
  let m := Cutoff.oldMeridian (coords j hj) (s j)
  apply IsConj.trans (b := e (move b (atStart a m)))
  · apply isConj_iff.mpr; exact ⟨q⁻¹,by simp [f,m,MulAut.conj_apply,mul_assoc]⟩
  · rw [move_trans]; exact h j hj (b.trans a)

private theorem first_powers (z : Zc) : DiskReduction.first (Cutoff.oldEdge C (s i)) z = oldμ ^ z.toAdd := by
  change Cutoff.oldEdge C (s i) (z,1) = _
  rw [Cutoff.old_edge_powers]; simp

private theorem new_mark :
    group_step p L arcs o v l hl i hi (s i) (Cutoff.newMeridian C (s i)) =
      left (DiskReduction.first (Cutoff.oldEdge C (s i))) (edgeMap arcs s i) oldμ := by
  have h : Cutoff.geometricPushout C (s i) (Cutoff.newMeridian C (s i)) = left _ _ oldμ := by
    unfold Cutoff.geometricPushout Cutoff.newMeridian
    rw [TwoOpen.presentation_fromU,Cutoff.old_incidence,MulEquiv.apply_symm_apply]
    rfl
  have hz (z : Zc) : Cutoff.oldEdge C (s i) (1,z) = 1 := by
    rw [Cutoff.old_edge_powers,slope p L arcs o v l hl i hi (s i)]; simp
  change DiskReduction.toDisk _ _ hz (Cutoff.geometricPushout C (s i) _) = _
  rw [h]; unfold DiskReduction.toDisk; exact lift_left ..

private abbrev newestPoint := DiskTransport.toNextStage p L arcs o v l hl i hi (xyz).val
private abbrev updateEquiv := loopEquiv (DiskTransport.toNextStage p L arcs o v l hl i hi).toHomotopyEquiv (xyz).val
/-- The positive overlap meridian of the new embedding, in the actual updated stage. -/
def newestMeridian := updateEquiv p L arcs o v s l hl i hi (Cutoff.newMeridian C (s i))
local notation "pos" => Multiplicative.ofAdd (1:ℤ)

private theorem advance {H : Type} [Group H] {x : X p L arcs l} (m : Zc →* H) (e : Loops _ x ≃* H)
    (h : Coherent p L arcs o v s l hl e (m pos)) (hl' : (l++[i]).Nodup) :
    ∃ f : Loops _ (newestPoint p L arcs o v s l hl i hi) ≃* GroupPushout m (edgeMap arcs s i),
      f (newestMeridian p L arcs o v s l hl i hi) = left m _ (m pos) ∧
      Coherent p L arcs o v s (l++[i]) hl' f (left m _ (m pos)) := by
  obtain ⟨η,hm,coh⟩ := align p L arcs o v s l hl i hi (m pos) e h
  let a := DiskReduction.first (Cutoff.oldEdge C (s i))
  let k := edgeMap arcs s i
  have eqn (z : Zc) : η (a z) = m z := by
    rw [show a z = oldμ ^ z.toAdd from first_powers ..,map_zpow,hm]
    exact (MonoidHom.apply_mint _ m z).symm
  let w := diagramEquiv a k m k η (MulEquiv.refl _) (MulEquiv.refl _) eqn (fun _ => rfl)
  have wl (u : Cutoff.OldGroup C (s i)) : w (left a k u) = left m k (η u) := by
    change congrMap a k m k η (MulEquiv.refl _) (MulEquiv.refl _) eqn (fun _ => rfl) (left a k u) = _
    unfold congrMap; rw [lift_left]; rfl
  let t := updateEquiv p L arcs o v s l hl i hi
  let d := group_step p L arcs o v l hl i hi (s i)
  let f := (t.symm.trans d).trans w
  have cancel (u) : f (t u) = w (d u) := by simp [f]; rfl
  refine ⟨f,?_,?_⟩
  · exact (cancel _).trans ((congrArg w (new_mark p L arcs o v s l hl i hi)).trans
      ((wl oldμ).trans (congrArg (left m k) hm)))
  · intro j hj path
    have fresh : j ∉ l := fun h => hj (List.mem_append_left _ h)
    have hjne : j ≠ i := by intro hji; subst j; exact hj (by simp)
    let Cj := coords j fresh
    let D := DiskTransport.chart_disjoint p L arcs o v l hl i j hi fresh hjne
    let b := connector C Cj (s i) (s j) D
    let u := newAt C Cj (s i) (s j) D b
    let old := oldAt C Cj (s i) (s j) D b
    have hu : d u = left a k old := marked_at C Cj (s i) (s j) D b (slope p L arcs o v l hl i hi (s i))
    have hn := DiskTransport.next_marked p L arcs o v l hl i j hi fresh hjne (s i) (s j) b
    let post := ((b.map (into ((C).outside (arcs i) (s i).radius)).continuous).map
      (DiskTransport.toNextMap p L arcs o v l hl i hi).continuous)
    let newμ := Cutoff.oldMeridian (next p L arcs o v (l++[i]) hl' j hj) (s j)
    have hpost : t u = atStart post newμ := hn
    apply (map_conj f.toMonoidHom (conjugate_paths path post newμ)).trans
    have fe : f (atStart post newμ) = left m k (η old) := (congrArg f hpost.symm).trans ((cancel u).trans
      ((congrArg w hu).trans (wl old)))
    change IsConj (f (atStart post newμ)) (left m k (m pos))
    apply IsConj.trans (b := left m k (η old))
    · exact fe ▸ IsConj.refl _
    · exact map_conj (left m k) (coh j fresh (oldPath C Cj (s i) (s j) D b))

private theorem index_step {x : X p L arcs l}
    (e : Loops _ x ≃* DiskIndex.Ambient (edgeMap arcs s) l)
    (h : Coherent p L arcs o v s l hl e (DiskIndex.base (edgeMap arcs s) l pos)) (hl' : (l++[i]).Nodup) :
    ∃ f : Loops _ (newestPoint p L arcs o v s l hl i hi) ≃* DiskIndex.Ambient (edgeMap arcs s) (l++[i]),
      f (newestMeridian p L arcs o v s l hl i hi) = DiskIndex.base (edgeMap arcs s) (l++[i]) pos ∧
      Coherent p L arcs o v s (l++[i]) hl' f (DiskIndex.base (edgeMap arcs s) (l++[i]) pos) := by
  obtain ⟨f,hf,cf⟩ := advance p L arcs o v s l hl i hi (DiskIndex.base (edgeMap arcs s) l) e h hl'
  let a := DiskIndex.attach (edgeMap arcs s) l i hi
  have ha := DiskIndex.attach_left_base (edgeMap arcs s) l i hi pos
  refine ⟨f.trans a,(congrArg a hf).trans ha,?_⟩
  intro j hj b
  exact ha ▸ (map_conj a.toMonoidHom (cf j hj b))

private theorem partialGroup (i₀ : Fin g) :
    ∃ x : X p L arcs l, ∃ f : Loops _ x ≃* DiskIndex.Ambient (edgeMap arcs s) l,
      Coherent p L arcs o v s l hl f (DiskIndex.base (edgeMap arcs s) l pos) := by
  induction l using List.reverseRecOn with
  | nil =>
    let e := DiskInitialMark.initial p L o v arcs i₀ (s i₀)
    let d := DiskIndex.empty (edgeMap arcs s)
    refine ⟨_,e.trans d,?_⟩
    intro j hj b
    have hj' := DiskInitialMark.initial_all p L o v arcs i₀ j (s i₀) (s j) b
    apply isConj_iff.mpr
    exact ⟨1,by simp only [one_mul,inv_one,mul_one]; exact (congrArg d hj').trans (DiskIndex.empty_apply ..)⟩
  | append_singleton l i ih =>
    have h₀ := (List.nodup_append.mp hl).1
    have hi : i ∉ l := fun hi => (List.nodup_append.mp hl).2.2 i hi i (by simp) rfl
    obtain ⟨x,e,he⟩ := ih h₀
    obtain ⟨f,_,cf⟩ := index_step p L arcs o v s l h₀ i hi e he hl
    exact ⟨_,f,cf⟩

/-- At any nonempty stage, the actual geometric meridian of the most recent
attachment represents the common, signed edge generator of the entire
indexed amalgam. Every still-unused disk circle is in that conjugacy class. -/
theorem indexed_stage :
    ∃ f : Loops _ (newestPoint p L arcs o v s l hl i hi) ≃* DiskIndex.Ambient (edgeMap arcs s) (l++[i]),
      f (newestMeridian p L arcs o v s l hl i hi) = DiskIndex.base (edgeMap arcs s) (l++[i]) pos ∧
      ∀ (j : Fin g) (hj : j ∉ l++[i])
        (b : Path (newestPoint p L arcs o v s l hl i hi) (Cutoff.oldTorus
          (next p L arcs o v (l++[i]) (List.nodup_append_comm.mpr (by simpa [hi] using hl)) j hj) (s j) (1,1))),
        IsConj (f (atStart b (Cutoff.oldMeridian (next p L arcs o v (l++[i])
          (List.nodup_append_comm.mpr (by simpa [hi] using hl)) j hj) (s j))))
          (DiskIndex.base (edgeMap arcs s) (l++[i]) pos) := by
  obtain ⟨_,e,he⟩ := partialGroup p L arcs o v s l hl i
  exact index_step p L arcs o v s l hl i hi e he _

private def markAt {L' : List (Fin g)} (eqn : l++[i]=L') :
    (x : X p L arcs L') × Loops _ x :=
  eqn ▸ (⟨newestPoint p L arcs o v s l hl i hi,newestMeridian p L arcs o v s l hl i hi⟩ :
    (x : X p L arcs (l++[i])) × Loops _ x)

private theorem persisted {L' : List (Fin g)} (eqn : l++[i]=L') :
    let a := markAt p L arcs o v s l hl i hi eqn
    ∃ f : Loops _ a.1 ≃* DiskIndex.Ambient (edgeMap arcs s) L', f a.2 = DiskIndex.base (edgeMap arcs s) L' pos := by
  subst L'
  obtain ⟨f,hf,_⟩ := indexed_stage p L arcs o v s l hl i hi
  exact ⟨f,hf⟩

/-- Terminal complement of the actual geometric preliminary embedding. The
last chart meridian maps exactly to the common positive generator of the
unrestricted indexed pushout of the g long-knot complement groups. -/
theorem preliminary_marked (full : l++[i] = List.finRange g) :
    let a := markAt p L arcs o v s l hl i hi full
    ∃ f : Loops (OpenComplement (preliminary p L arcs)) a.1 ≃* Monoid.PushoutI (edgeMap arcs s),
      f a.2 = Monoid.PushoutI.base (edgeMap arcs s) pos := by
  obtain ⟨f,hf⟩ := persisted p L arcs o v s l hl i hi full
  let e := DiskIndex.all (edgeMap arcs s)
  exact ⟨f.trans e,(congrArg e hf).trans (DiskIndex.all_base ..)⟩


private theorem full_ne (hg : 0 < g) : List.finRange g ≠ [] := by
  intro he
  have h := congrArg List.length he
  simp at h
  omega

/-- The last overlap meridian in the preliminary embedding, including its
actual chart basepoint and the equality identifying the final ordered list. -/
def terminalMeridian (hg : 0 < g) :
    (x : OpenComplement (preliminary p L arcs)) × Loops _ x := by
  let ids := List.finRange g
  let j := ids.getLast (full_ne hg)
  have eqn : ids.dropLast ++ [j] = ids := List.dropLast_concat_getLast _
  have n : (ids.dropLast ++ [j]).Nodup := by rw [eqn]; exact List.nodup_finRange g
  have h := List.nodup_append_comm.mp n
  have hi : j ∉ ids.dropLast := (List.nodup_cons.mp h).1
  exact markAt p L arcs o v s ids.dropLast (List.nodup_append.mp n).1 j hi eqn

/-- The signed group of the complement of the actual preliminary surface,
for every positive number of disks, with no chosen order decomposition. -/
theorem terminal (hg : 0 < g) :
    let a := terminalMeridian p L arcs o v s hg
    ∃ f : Loops (OpenComplement (preliminary p L arcs)) a.1 ≃* Monoid.PushoutI (edgeMap arcs s),
      f a.2 = Monoid.PushoutI.base (edgeMap arcs s) pos :=
  preliminary_marked p L arcs o v s _ _ _ _ (List.dropLast_concat_getLast (full_ne hg))

end EmbeddedSurfaces.Geometry.Seed.DiskAssembly

#print axioms EmbeddedSurfaces.Geometry.Seed.DiskAssembly.indexed_stage
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskAssembly.terminal
