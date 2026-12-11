import SurfaceConcordance.EightUniformPair
import SurfaceConcordance.SevenFurther

/-! The retained closed star for the stabilized case keeps both protected
regions. Its collapse is homotopic to the composite of the first pinch
with the history pinch. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
open GraphBuild.Stabilize
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) Y]
    {K : Set Y} {L : Set X} {i : Y → X}

/-- A simultaneous gluing over Y retaining two regions. K is in Y, L in
the already stabilized manifold X. A single free point in the original
open part suffices for all subsequent disk motions. -/
def Pinched (K : Set Y) (i : Y → X) (L : Set X) (j : X → W) (c : C(W,Y)) : Prop :=
  InjOn j L ∧ (∀ x ∈ L, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x) ∧
  ∃ (m : ℕ) (R : Fin m → Leaf) (A : Disks 4 (Fin m) Y)
    (F : ClosedSum W A (P:=fun r => (R r).M) (fun r => (R r).ball) (fun r => (R r).seam)),
    (∃ d : C(W,Y), StarPinch F d ∧ c.Homotopic d) ∧
    Nonempty (Extension A) ∧
    (∀ y ∈ K, ∃ h : y ∈ A.remains, F.base ⟨y,h⟩ = j (i y)) ∧
    ∃ z : A.remains, (∀ n x, A.e n x ≠ z.val) ∧ F.base z ∉ j '' L

theorem pinch_first {D : Disks 4 Unit Y} {P : Type} [TopologicalSpace P] [T2Space P]
    [PathConnectedSpace P] {T : Disks 4 Unit P} {ψ : Rim ≃ₜ Rim}
    (G : Step X D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (off : K ⊆ (range (D.e ()))ᶜ)
    (gap : ∃ z, z ∉ range (D.e ()) ∧ i z ∉ L) :
    ∀ {r : C(X,Y)}, Pinches G r → Pinched K i L id r := by
  intro r pin
  let C : New (empty Y) := ⟨D.e (),D.inj (),fun n => Fin.elim0 n⟩
  let F := initial Y (P:=fun _ => P) (fun _ => T) (fun _ => ψ)
  have h : Aligned (P:=fun _ : Fin 1 => P) (B:=fun _ => T) (φ:=fun _ => ψ)
      F (Homeomorph.refl Y) D C := fun _ => rfl
  let E : Extension C.more :=
    { chart := fun _ => eD.chart ()
      emb := fun _ => eD.emb ()
      disj := fun u v ne => (ne (by omega)).elim
      agrees := by
        intro u x
        rw [show u = 0 by omega]
        exact eD.agrees () x }
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  let R : Fin 1 → Leaf := fun _ => ⟨P, inferInstance, inferInstance, inferInstance,p,T,eT,ψ⟩
  have holds (z) (hz : z ∉ range (D.e ())) : z ∈ C.more.remains :=
    C.mem.mpr ⟨empty_all _,fun y _ eq => hz ⟨y,eq⟩⟩
  refine ⟨injOn_id _, fun x _ => (Diffeomorph.refl (𝓡 4) X ∞).isLocalDiffeomorph x,1,R,C.more,
    h.join G,⟨r,⟨fun x => pin.1 _,?second⟩,.refl _⟩,⟨E⟩,fun y hy => ⟨holds y (off hy),(l y (off hy)).1.symm⟩,?_⟩
  case second =>
    intro n
    rw [show n = 0 by omega]
    exact pin.2
  obtain ⟨z,hz,out⟩ := gap
  refine ⟨⟨z,holds z hz⟩,?_,?_⟩
  · intro r x
    rw [show r = 0 by omega]
    exact fun eq => hz ⟨x,eq⟩
  · rintro ⟨u,hu,eq⟩
    have same : u = i z := eq.trans (l _ hz).1.symm
    exact out (same ▸ hu)


section
variable [CompactSpace Y] [T2Space Y]
    {ι : Type*} [Finite ι] {S : ι → Type*} [∀ r,TopologicalSpace (S r)]
    [∀ r,ChartedSpace (Euc 2) (S r)] [∀ r,IsManifold (𝓡 2) ∞ (S r)]
    [∀ r,T2Space (S r)] [∀ r,SecondCountableTopology (S r)] [∀ r,CompactSpace (S r)]
variable {V : Type} [TopologicalSpace V] [ChartedSpace (Euc 4) V]
    [IsManifold (𝓡 4) ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    {D : Disks 4 Unit W} {j : X → W}

theorem Pinched.step {c : C(W,Y)} (prev : Pinched K i L j c) (comp : IsCompact L) (ne : L.Nonempty)
    (sub : i '' K ⊆ L) (o : InteriorOrientation (𝓡 4) W)
    (s : ∀ i,C(S i,space (𝓡 4) W)) (es : ∀ i,InteriorEmbedding (𝓡 4) (s i))
    (b : C(Disk,space (𝓡 4) W)) (pos : PositiveInterior (𝓡 4) o b)
    (ds : Disjoint (range b) (⋃ i,range (s i)))
    (disk : ∀ x,D.e () x = (b x).val)
    (Q : Leaf) (G : Step V D Q.ball Q.seam) (q : W → V)
    (agrees : ∀ x : D.remains, q x.val = G.base x)
    (smooth : ∀ x ∉ range (D.e ()), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ q x) :
    ∀ {r : C(V,W)}, Pinches G r → ∃ m : Diffeomorph (𝓡 4) (𝓡 4) W W ∞, Pinched K i L (q ∘ m ∘ j) (c.comp r) ∧
      ∀ r y,m (s r y).val = (s r y).val := by
  intro r pin
  obtain ⟨inj,loc,k,R,A,F,⟨d,sp,hom⟩,⟨E⟩,keep,z,off,out⟩ := prev
  let R' : Fin (k+1) → Leaf := Fin.cons Q R
  let B := fun r => (R' r).ball
  let ψ := fun r => (R' r).seam
  let F' : Old W A (P:=fun n => (R' n).M) B ψ := F
  have cl : IsClosed (j '' L) := (comp.image_of_continuousOn
    (fun x hx => (loc x hx).contMDiffAt.continuousAt.continuousWithinAt)).isClosed
  let U := F'.core \ j '' L
  have op : IsOpen U := F'.core_open.sdiff cl
  have center : F.base z ∈ U := ⟨(F'.in_core z).mpr off,out⟩
  have free : (U \ {F.base z}).Nonempty := by
    by_contra h
    have eq : U = {F.base z} :=
      Subset.antisymm (fun x hx => by_contra fun bad => h ⟨x,hx,bad⟩) (singleton_subset_iff.mpr center)
    have all : U = univ := IsClopen.eq_univ ⟨eq.symm ▸ isClosed_singleton,op⟩ ⟨_,center⟩
    obtain ⟨x,hx⟩ := ne
    exact (show j x ∈ U from all.symm ▸ mem_univ _).2 (mem_image_of_mem j hx)
  obtain ⟨x,hx⟩ := free
  obtain ⟨C,m,al,ext,small,mov,fix⟩ := align_with_homotopy (𝓡 4) o s es b pos ds
    (P:=fun n => (R' n).M) (B:=B) (φ:=ψ) F' E (U \ {F.base z})
    (op.sdiff isClosed_singleton) (fun _ h => h.1.1)
    ⟨⟨x,BoundarylessManifold.isInteriorPoint⟩,hx⟩ disk
  have clear (u) (hu : u ∈ insert (F.base z) (j '' L)) : m u ∉ range (D.e ()) := by
    rintro ⟨x,eq⟩
    have same : F.base (C.asOld x) = u := m.injective ((al x).trans eq)
    rcases hu with h|h
    · exact (small x).2 (same.trans h)
    · exact (small x).1.2 (same.symm ▸ h)
  have qi (u) (hu : u ∈ insert (F.base z) (j '' L)) (v) (hv : v ∈ insert (F.base z) (j '' L))
      (eq : q (m u) = q (m v)) : u = v := by
    let a : D.remains := ⟨_,outside_remains D (clear u hu)⟩
    let c : D.remains := ⟨_,outside_remains D (clear v hv)⟩
    exact m.injective (congrArg Subtype.val (G.left.injective
      ((agrees a).symm.trans (eq.trans (agrees c)))))
  have img (x) (hx : x ∈ L) : j x ∈ insert (F.base z) (j '' L) := .inr (mem_image_of_mem j hx)
  have ret (u : A.remains) (hu : F.base u ∈ insert (F.base z) (j '' L)) :
      ∃ h : u.val ∈ C.more.remains, (al.join G).base ⟨u.val,h⟩ = q (m (F.base u)) := by
    have h := (al.base_iff u).mp (outside_remains D (clear _ hu))
    exact ⟨h,(agrees (al.toBase ⟨u.val,h⟩)).symm⟩
  refine ⟨m,⟨?_,?_,k+1,R',C.more,al.join G,
    ⟨_,star_step al G sp pin,hom.comp (mov.comp (.refl r))⟩,ext,?_,?_⟩,fix⟩
  · exact fun u hu v hv e => inj hu hv (qi _ (img u hu) _ (img v hv) e)
  · exact fun u hu => ((loc u hu).comp (K:=𝓡 4) (P:=W) (m.isLocalDiffeomorph _)).comp
      (K:=𝓡 4) (P:=V) (smooth _ (clear _ (img u hu)))
  · intro y hy
    obtain ⟨h,eq⟩ := keep y hy
    obtain ⟨a,e⟩ := ret ⟨y,h⟩ (eq.symm ▸ img _ (sub (mem_image_of_mem i hy)))
    exact ⟨a,e.trans (congrArg (q ∘ m) eq)⟩
  · obtain ⟨a,e⟩ := ret z (.inl rfl)
    refine ⟨⟨z.val,a⟩,?_,?_⟩
    · intro n
      cases n using Fin.cases with
      | zero =>
        intro t eq
        exact (small t).2 (congrArg F.base (show C.asOld t = z from Subtype.ext eq))
      | succ r => exact off r
    · rintro ⟨x,hx,eq⟩
      exact out ⟨x,hx,qi _ (img x hx) _ (.inl rfl) (eq.trans e)⟩


end
variable [CompactSpace Y] [T2Space Y]
    {ι : Type} [Finite ι] {S : ι → Type} [∀ r,TopologicalSpace (S r)]
    [∀ r,ChartedSpace (Euc 2) (S r)] [∀ r,IsManifold (𝓡 2) ∞ (S r)]
    [∀ r,T2Space (S r)] [∀ r,SecondCountableTopology (S r)] [∀ r,CompactSpace (S r)]
variable {k : ℕ} {R : Fin k → Type} [∀ r,TopologicalSpace (R r)]
    {T : ∀ r,Disks 4 Unit (R r)} {ψ : Fin k → Rim ≃ₜ Rim}
    {a : ∀ r,S r → X} {g : ∀ r,S r → W}

theorem retain_pinched (H : History X k R T ψ W) {c : C(W,X)} {u : C(X,Y)}
    (hc : H.Retracts c) (ad : H.Admits a g)
    (p : ∀ r,R r) (haus : ∀ r,T2Space (R r)) (path : ∀ r,PathConnectedSpace (R r))
    (ext : ∀ r,Extension (T r))
    (st : Pinched K i L id u) (comp : IsCompact L) (ne : L.Nonempty)
    (sub : i '' K ⊆ L) :
    ∃ j : X → W, Pinched K i L j (u.comp c) ∧ ∀ r y, j (a r y) = g r y := by
  induction H with
  | refl =>
    change g = a at ad
    change c = ContinuousMap.id X at hc
    subst g c
    exact ⟨id,st,fun _ _ => rfl⟩
  | @attach k P tp B φ W V tw tv cw cv mw hw sw conn o prev b pos D disk G q agrees loc ih =>
    obtain ⟨d,r,hd,hr,rfl⟩ := hc
    obtain ⟨s,es,prev,ds,next⟩ := ad
    obtain ⟨j,ret,fixed⟩ := ih hd prev (fun n => p n.succ) (fun n => haus n.succ) (fun n => path n.succ) (fun n => ext n.succ)
    let Q : Leaf := ⟨P 0, inferInstance, haus 0, path 0,
      p 0,B 0,ext 0,φ 0⟩
    obtain ⟨m,ok,fix⟩ := ret.step comp ne sub o s es b pos ds disk Q G q agrees loc hr
    refine ⟨_,ok,?_⟩
    intro r y
    obtain ⟨h,nx⟩ := next r y
    change q (m (j (a r y))) = _
    rw [fixed,fix]
    exact (agrees ⟨_,h⟩).trans nx


end SurfaceConcordance.Sum.Glue.Six.History
