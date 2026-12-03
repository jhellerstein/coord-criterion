import CoordCriterion.Distributed.Systems
import CoordCriterion.Distributed.SystemConfluence
import CoordCriterion.CALM.TransientConflict
import CoordCriterion.Figures
import CoordCriterion.CAP.Coordination
import CoordCriterion.CAP.TwoPhaseCommit
import CoordCriterion.CAP.TimeoutAbort
import CoordCriterion.Appendix.TransactionBases.NoReads
import CoordCriterion.Paper.AppG_TransactionBases
import CoordCriterion.Appendix.TransactionBases.CommitmentEvent
import CoordCriterion.Appendix.ComponentSystems
import CoordCriterion.Appendix.DeploymentExamples
import CoordCriterion.Appendix.Deployment
import CoordCriterion.Instances.QueryRefinements

/-!
# Paper §4.1–4.3: Distributed Execution (statement layer)

Covers `paper/distributed-histories.tex` (§4.1 Distributed histories, §4.2
Distributed consistency, with the paragraph *Message data*) and
`paper/distributed.tex` §4.3 Systems and canonical runs (it stops before
§4.4 The Complete CAP theorem).  The paragraph *Exchanging outputs* and the
proofs of §4 are in Appendix `app:proofs-sec4`
(`Paper/AppB_ProofsDistributed.lean`).

How to read this file.  Read it side by side with the paper.  Entries appear in
paper order under headers named after the paper's subsections.  Each numbered
result is named by its LaTeX label (`«def:strategy»`,
…); an unlabeled claim of the text is named `«<enclosing label>/<slug>»`.  Each
docstring quotes the paper (LaTeX lightly turned into Unicode) and, where the
Lean statement reads differently, says how the two correspond.  Statements are
written out in full; the proofs are one-line references to the library
(`CoordCriterion/Distributed/*.lean`, `CAP/Model.lean`, `Figures.lean`,
`Appendix/TransactionBases/*.lean`), where the modeling choices are
documented.

Global reading conventions: sets are predicates, finite families are `List`s
or functions on `Fin n`, the participant set `𝒩` is `Fin n`, `≼` is the
specification's order (`a ≼ b`: `b` extends `a`), a state `(i,R)` is a
`State sp` with `cur = i` and table `R`, and `R[out ⪰ o]` is `outputTable σ o`.
-/

namespace CC.Paper

open CC Classical

variable {I O : Type} [PO I] [PO O]

/-! ## Distributed histories (§4.1, `sec:histories`) -/

/-- **Def. `def:distributed-history`** (Distributed history, history event),
the carrier.  "A distributed history `H` is a finite set of history events,
each an occurrence at one participant of a specification event, `send(m)`,
or `receive(m)` …"

Lean: participants are `Fin n`; each participant has a finite `List` of local
events (`Dist.LEv`: `io e`, `send x m`, `recv x m` with a message identifier
`x` and a message `m = (j, d) : Option I × D`, `none` playing `∅`).  The list
order *is* item 1, the total local order.  The initial inputs `i_p` are
`H.init`.  "Commitment events are a third kind of specification event, so a
distributed history may contain them" (§4.2, after Def.
`def:commitment-event`); histories a system produces are modeled with them as
`CAP.LEv.commitment γ` in `CAP/Model.lean`, whose well-formedness includes them in
item 3. -/
abbrev «def:distributed-history» (I O D : Type) (n : Nat) := Dist.History I O D n

/-- Def. `def:distributed-history`, items 2–4: "for each receive, a matching
send of the same message at another participant, each send matching at most
one receive; for each participant `p`, its specification events, in local
order, form a defined transition sequence from `σ_P(i_p)` …; and no history
event happens before itself."

Lean: `History.WF`.  "Each send matching at most one receive" is read as
"send identifiers are unique and receive identifiers are unique"
(`send_unique`, `recv_unique`); "no history event happens before itself" is
`acyclic` (`History.Acyclic`: happens-before is irreflexive).  `CC.Dist.WF0`
drops the uniqueness and acyclicity clauses (see
`«prop:distributed-consistency/literal-matching»`).  The system model
`CAP/Model.lean` has the same clauses (`CAP.WF`: `RecvUnique`, `Acyclic`);
an acyclic history with matched receives can be laid out in time
(`CAP.causal_iff_acyclic`). -/
abbrev «def:distributed-history/well-formed» {D : Type} {n : Nat} (sp : Spec I O)
    (H : Dist.History I O D n) : Prop :=
  H.WF sp

/-- **Def. `def:happens-before`** (Happens-before).  "Happens-before is the
transitive closure of the local orders of a distributed history and of each
send preceding its matching receive." -/
abbrev «def:happens-before» {D : Type} {n : Nat}
    (H : Dist.History I O D n) : Dist.Pos n → Dist.Pos n → Prop :=
  H.HB

/-- **Def. `def:consistent-cut`** (Consistent cut).  "A consistent cut `C` is
a subset of history events closed under happens-before." -/
abbrev «def:consistent-cut» {D : Type} {n : Nat}
    (H : Dist.History I O D n) (C : Dist.Pos n → Prop) : Prop :=
  H.IsCut C

/-- "A consistent cut contains a prefix of each participant's history events,
so by item 3 it determines one run per participant."

Lean: (a) the cut is a prefix of length `c ≤ |H_p|` at each `p`; (b) an
endpoint exists; (c) it is unique.  Together these say "one run per
participant". -/
theorem «sec:histories/cut-determines-runs» {D : Type} {n : Nat} (sp : Spec I O)
    (H : Dist.History I O D n) (hW : H.WF sp) (C : Dist.Pos n → Prop) (hC : H.IsCut C) :
    (∀ p, ∃ c, c ≤ (H.ev p).length ∧ ∀ k, C (p, k) ↔ k < c) ∧
    (∃ σs : Fin n → State sp, H.Endpoint sp C σs) ∧
    (∀ σs σs' : Fin n → State sp, H.Endpoint sp C σs → H.Endpoint sp C σs' → σs = σs') :=
  ⟨hC.cut_prefix, Dist.History.endpoint_exists hW hC,
    fun _ _ => Dist.History.endpoint_unique⟩

/-- **Def. `def:participant-run`** (Participant run).  "At a consistent cut
`C`, the specification events of `C` at participant `p`, in local order, form
its participant run … whose final state we write `σ_p(C)`."

Lean: relational — `σs p` is the final state of `p`'s input/output events in
the cut (existence and uniqueness: `«sec:histories/cut-determines-runs»`). -/
abbrev «def:participant-run» {D : Type} {n : Nat} (sp : Spec I O)
    (H : Dist.History I O D n) (C : Dist.Pos n → Prop) (σs : Fin n → State sp) : Prop :=
  H.Endpoint sp C σs

/-- **Def. `def:endpoint`** (Endpoint).  "The endpoint of a consistent cut
`C` is `end(H,C) = (σ_p(C))_{p∈𝒩}`."  Lean: `σs` is the family of final states
across participants, i.e. `H.Endpoint sp C σs`. -/
abbrev «def:endpoint» {D : Type} {n : Nat} (sp : Spec I O)
    (H : Dist.History I O D n) (C : Dist.Pos n → Prop) (σs : Fin n → State sp) : Prop :=
  H.Endpoint sp C σs

/-- Def. `def:participant-run`: a participant run is "a run (Definition run)". -/
theorem «def:participant-run/is-run» {D : Type} {n : Nat} {sp : Spec I O}
    {H : Dist.History I O D n} {C : Dist.Pos n → Prop} {σs : Fin n → State sp}
    (h : H.Endpoint sp C σs) : ∀ p, IsRun (σs p) :=
  h.isRun

/-- **Fig. participant-runs** (`fig:participant-runs`).  "Two histories
from `σ_a = σ_P(a__)` to `σ_1 = (ab_, R_1)` … In Figure participant-runs, the
input `ab_` reaches `q` directly (a) or through a message from `p` (b).  The histories
differ, but at either cut each participant run is `input(ab_)`, so both
endpoints are `(σ_1, σ_1)`."

Lean, for the election `elec` and any message data `d`: the direct-delivery
history `H_d` and the forwarded-delivery history `H_f` (where `p = 0` sends
`m = (ab_, d)` and `q = 1` receives it) are both well formed, the endpoint of
each final cut is `(σ_P(ab_), σ_P(ab_))`, and the histories differ.  Here
`σ_1 = σ_P(ab_)`, whose table `R_1` is panel (b) of Fig. election-frames
(`CC.Figures.Elec.panel_b`). -/
theorem «fig:participant-runs» (D : Type) (d : D) :
    (Dist.Hd CALM.Res D CALM.bad CALM.bab).WF CALM.elec ∧
    (Dist.Hf CALM.Res CALM.bad CALM.bab d).WF CALM.elec ∧
    (Dist.Hd CALM.Res D CALM.bad CALM.bab).Endpoint CALM.elec
      (Dist.Hd CALM.Res D CALM.bad CALM.bab).InH (fun _ => canon CALM.elec CALM.bab) ∧
    (Dist.Hf CALM.Res CALM.bad CALM.bab d).Endpoint CALM.elec
      (Dist.Hf CALM.Res CALM.bad CALM.bab d).InH (fun _ => canon CALM.elec CALM.bab) ∧
    (Dist.Hd CALM.Res D CALM.bad CALM.bab).ev ≠ (Dist.Hf CALM.Res CALM.bad CALM.bab d).ev :=
  Dist.fig_participant_runs CALM.elec (by decide) ⟨_, rfl⟩ d

/-- The general form of Fig. `fig:participant-runs`: for any specification and
any `i ≼ j` with a row at `j`, both histories end at `(σ_P(j), σ_P(j))`. -/
theorem «fig:participant-runs/general» {D : Type} (sp : Spec I O) {i j : I} (hij : i ≼ j)
    (hj : ∃ u, sp.P j u) (d : D) :
    (Dist.Hd O D i j).WF sp ∧ (Dist.Hf O i j d).WF sp ∧
    (Dist.Hd O D i j).Endpoint sp (Dist.Hd O D i j).InH (fun _ => canon sp j) ∧
    (Dist.Hf O i j d).Endpoint sp (Dist.Hf O i j d).InH (fun _ => canon sp j) ∧
    (Dist.Hd O D i j).ev ≠ (Dist.Hf O i j d).ev :=
  Dist.fig_participant_runs sp hij hj d

/-! ## Distributed consistency (§4.2, `sec:distributed-consistency`) -/

/-- "A continuation of a history at a consistent cut `C` is a history `H'` that
extends the history events of `C` with further history events after them."

Lean: same initial inputs and the same events at every position of `C`; since
`C` is a prefix at each participant, the new events come after. -/
abbrev «sec:distributed-consistency/continuation» {D : Type} {n : Nat}
    (H H' : Dist.History I O D n) (C : Dist.Pos n → Prop) : Prop :=
  H.Extends H' C

/-- "Let `j` be a common input extension of the participants' current inputs
at a consistent cut `C`.  The cut `C` is confluent at `j` when some
continuation at `C` has a final cut with endpoint `((j,R))_{p∈𝒩}` for some
`R`, so that every participant ends in the same state `(j,R)`." -/
abbrev «sec:distributed-consistency/cut-confluent» {D : Type} {n : Nat} (sp : Spec I O)
    (H : Dist.History I O D n) (C : Dist.Pos n → Prop) (j : I) : Prop :=
  H.CutConfluentAt sp C j

/-- "History events at different participants are independent, so this holds
exactly when the participant runs at `C` are confluent at `j`." -/
theorem «sec:distributed-consistency/cut-confluent-iff-runs» {D : Type} {n : Nat}
    {sp : Spec I O} {H : Dist.History I O D n} (hW : H.WF sp) {C : Dist.Pos n → Prop}
    (hC : H.IsCut C) {σs : Fin n → State sp} (hE : H.Endpoint sp C σs) (j : I) :
    H.CutConfluentAt sp C j ↔ ∃ τ : State sp, τ.cur = j ∧ ∀ p, Reach (σs p) τ :=
  Dist.cut_confluent_iff hW hC hE j

/-- **Def. `def:distributed-consistency`** (Consistency of distributed
histories).  "The distributed histories of an I/O specification are
consistent when, for every finite participant set, every consistent cut of every history is confluent at every
common input extension of the participants' current inputs."

Lean: for message data of type `D`; "every finite participant set" is "every
`n`" (participants `Fin n`). -/
abbrev «def:distributed-consistency» (sp : Spec I O) (D : Type) : Prop :=
  Dist.DistConsistent sp D

/-- **Prop. `prop:distributed-consistency`** (Distributed consistency).  "The
runs of an I/O specification are consistent if and only if its distributed
histories are consistent."  Proof sketch: "First assume the runs are
consistent.  The participant runs at a cut are a finite family of runs, so
every cut is confluent at every common input extension, and the histories are consistent.  Now assume the
histories are consistent.  Any finite family of runs is the set of participant
runs at the final cut of a history whose participants exchange no messages, so
the runs are consistent." -/
theorem «prop:distributed-consistency» (sp : Spec I O) (D : Type) :
    sp.Consistent ↔ Dist.DistConsistent sp D :=
  Dist.consistent_iff_distConsistent sp D

/-- Prop. `prop:distributed-consistency` for the literal reading of item 2 of
Def. distributed-history ("a matching send"), without unique send
identifiers. -/
theorem «prop:distributed-consistency/literal-matching» (sp : Spec I O) (D : Type) :
    sp.Consistent ↔ Dist.DistConsistent0 sp D :=
  Dist.consistent_iff_distConsistent0 sp D

/-- "By Complete CALM, which reduces to Functional CALM with one output per
input, the distributed histories of a spec are consistent exactly when the
spec satisfies Lifted Monotonicity." -/
theorem «sec:distributed-consistency/lifted-monotonicity» (sp : Spec I O) (D : Type) :
    Dist.DistConsistent sp D ↔ sp.LiftedMono :=
  Dist.distConsistent_iff_liftedMono sp D

/-- **Corollary `cor:distributed-calm`** (Complete CALM at consistent cuts).
"A spec satisfies Lifted Monotonicity if and only if, in every finite
distributed history, every consistent cut is confluent at every common input
extension of the participants' current inputs."

Lean: `DistConsistent sp D` is precisely the quantified consistent-cut
property for message data `D`. -/
theorem «cor:distributed-calm» (sp : Spec I O) (D : Type) :
    sp.LiftedMono ↔ Dist.DistConsistent sp D :=
  (Dist.distConsistent_iff_liftedMono sp D).symm

/-- "For specs with Lifted Monotonicity, the common survivor test (Proposition
`prop:confluence`) gives a row `(j,u)` that every participant's state still
contains, where `j` is a common input extension of all participants' current
inputs; by Lemma run-residual, `u` extends everything they have emitted.  Each
participant can then perform `input(j)` and `output(u)` and reach the same state
without commitment (Proposition `prop:exposure-boundary`).  The spec guarantees
only that such a `u` exists; choosing it, communicating it, and scheduling the
events are left to the system."

Lean: `Dist.reconcile_cf` supplies `u`, proves that `(j,u)` survives in every
endpoint, and gives the commitment-free two-event continuation from each one. -/
theorem «sec:distributed-consistency/constructive-continuation» {sp : Spec I O}
    (hLM : sp.LiftedMono) (fam : List (State sp))
    (hrun : ∀ σ ∈ fam, IsRun σ) (j : I) (hj : ∀ σ ∈ fam, σ.cur ≼ j) :
    ∃ u, ∃ hu : sp.P j u, (∀ σ ∈ fam, σ.R j u) ∧
      ∀ σ ∈ fam, ExecCF σ [.input j, .output u] (meetState sp j u hu) :=
  Dist.reconcile_cf hLM fam hrun j hj

/-- **Cor. convergence** (`cor:convergence`).  "In any history of a monotone
functional specification, every participant whose current input at a
consistent cut is `j` is in state `σ_P(j)`.  Participants with the same current
input therefore agree, regardless of message paths, arrival order, or the
outputs they emitted."

Lean: `σs` is the endpoint of the cut; the first conjunct is "`σ_p(C) =
σ_P(cur)`", the second "same current input ⇒ same state". -/
theorem «cor:convergence» {D : Type} {n : Nat} {sp : Spec I O} (hm : sp.MonotoneF)
    (hf : sp.Functional) {H : Dist.History I O D n} {C : Dist.Pos n → Prop}
    {σs : Fin n → State sp} (hE : H.Endpoint sp C σs) :
    (∀ p, σs p = canon sp (σs p).cur) ∧
    (∀ p q, (σs p).cur = (σs q).cur → σs p = σs q) :=
  ⟨fun p => Dist.convergence (consistent_of_mono hm) hf hE p rfl,
    Dist.convergence_agree (consistent_of_mono hm) hf hE⟩

/-- After Cor. `cor:convergence`: "With several outputs per input, convergence
can fail even when the spec satisfies Lifted Monotonicity.  In Figure `fig:ambiguity-frames`(g), a run
at input `{s}` that emitted `{s→s1}` has subsumed the route sets that leave it
out, while a run at the same input that emitted nothing keeps them.
Consistency then guarantees only that such participants can be reconciled, not
that they agree."  The traceroute specification's runs are consistent; the run that
emitted `{s→s1}` at `{s}` and the canonical run at `{s}` end at the same input
in different states (the first has subsumed `{s→h}`, the second keeps it); and
the two are confluent at that input. -/
theorem «cor:convergence/relational-fails» :
    Figures.Trace.spec.Consistent ∧
      (IsRun Figures.Trace.stateG ∧ IsRun (canon Figures.Trace.spec .s) ∧
        Figures.Trace.stateG.cur = (canon Figures.Trace.spec .s).cur ∧
        ¬ Figures.Trace.stateG.R .s Figures.Trace.rH ∧
        (canon Figures.Trace.spec .s).R .s Figures.Trace.rH ∧
        Figures.Trace.stateG ≠ canon Figures.Trace.spec .s) ∧
      ConfluentAt [Figures.Trace.stateG, canon Figures.Trace.spec .s] .s := by
  have hc := Figures.Trace.directed.2.2.2
  have hd := Figures.Trace.state_depends_on_outputs
  refine ⟨hc, hd, hc _ ?_ .s ?_⟩
  · intro σ hσ
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact hd.1
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · exact hd.2.1
      · cases hσ
  · intro σ hσ
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact PO.refl _
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · exact PO.refl _
      · cases hσ

/-- The same failure on a minimal example: a consistent specification with one
input and outputs `lo ≼ hi` has a run ending at a non-canonical state. -/
theorem «cor:convergence/relational-fails-minimal» :
    CALM.specTwo.Consistent ∧ ∃ τ : State CALM.specTwo, IsRun τ ∧ τ ≠ canon CALM.specTwo τ.cur :=
  CALM.state_by_input_fails_relationally

/-- *Message data.*  "Data can influence which history events occur next at the
receiver, but can never directly change the receiver's
specification state, and nothing in the definitions above depends on it."  The
CIDR version says: "Data can influence a system's subsequent actions, but never
directly changes the state."

Lean: distributed consistency does not depend on the type `D` of message data
(sends and receives are filtered out of participant runs by `Dist.ioOf`). -/
theorem «sec:distributed-consistency/message-data» (sp : Spec I O) (D D' : Type) :
    Dist.DistConsistent sp D ↔ Dist.DistConsistent sp D' :=
  (Dist.consistent_iff_distConsistent sp D).symm.trans (Dist.consistent_iff_distConsistent sp D')

/-- *Message data*: "Participants may also share emitted outputs in `d`; this
does not change at which inputs a cut is confluent (Appendix `app:exchanging-outputs`)."
The entries are in `Paper/AppB_ProofsDistributed.lean`
(`«app:exchanging-outputs/cut»`). -/
theorem «sec:distributed-consistency/sharing-outputs» {D : Type} {n : Nat}
    {sp : Spec I O} {H : Dist.History I O D n} (hW : H.WF sp) {C : Dist.Pos n → Prop}
    (hC : H.IsCut C) {σs : Fin n → State sp} (hE : H.Endpoint sp C σs) (os : Fin n → List O)
    (hos : ∀ p, ∀ o ∈ os p, H.EmittedIn C o) (j : I) (hj : ∀ p, (σs p).cur ≼ j) :
    H.CutConfluentAt sp C j ↔ ∃ u, sp.P j u ∧ ∀ p, Dist.honor (σs p).R (os p) j u :=
  Dist.honor_cut_confluent hW hC hE os hos j hj

/-! ## Systems and canonical runs (§4.3, `sec:systems`)

A spec says which behaviors are permitted, not how a system chooses among them.  The section models those choices, then shows that their commitments
can be assessed against canonical runs regardless of system implementation
choices. -/

/-- "The registrar of Section election-story is a similar example.  When it
emits `⊥`, it also closes the polls (Figure election-frames(d)), although
emitting `⊥` does not require that commitment.  Closing the polls is the registrar's design
decision, as fixing orderings is 2PL's."

Lean: under any basis containing `closePolls`, the commitment event
`apply([closePolls])` followed by `output(⊥)` from `σ_P(ab_)` is a run ending
at panel (d); yet `⊥` is a legal output there and `Excluded_o` is empty, so
`output(⊥)` needs no commitment. -/
theorem «sec:systems/registrar» :
    (∀ B : CommitmentBasis CALM.elec, B Figures.closePolls →
      SysExec B (canon CALM.elec CALM.bab) [.commitment [Figures.closePolls], .output .bot]
        Figures.Elec.panelD) ∧
    Exposable (canon CALM.elec CALM.bab) .bot ∧
    (¬ ∃ k x, Excluded (canon CALM.elec CALM.bab) .bot k x) :=
  ⟨Figures.Elec.registrar_step, Figures.Elec.bot_alone_at_b.1,
    Figures.Elec.bot_alone_at_b.2.1⟩

/-! The systems section generalizes the earlier construction: "Sections
functional-calm–complete-calm used only the canonical commitment `x_o` that an
output requires.  Systems may commit earlier or remove more alternatives, as
these examples do, by applying other commitments (Definition commitment).  The
ordering commitment `order(A,B)` is one: it removes the serial orders with `B`
before `A`, and no surviving order with `A` before `B` extends any of them."
(Def. `def:commitment` is in `Paper/S2_FunctionalCALM.lean`; that `order(A,B)`
is a commitment is its type, `Txn.Partial.order A B : Commitment _`, and
Fig. `fig:cc-commitments` below.) -/

/-- **Def. `def:local-history`** (Local history).  "A local history of
participant `p` is a finite sequence of `p`'s history events, including the
messages it has received."

Lean: for a `CAP.History sp D n`, participant `p`'s local history is
`H p : List (CAP.LEv sp D n)`; the events are inputs, outputs, sends,
receives, and commitment events `CAP.LEv.commitment γ`. -/
abbrev «def:local-history» (sp : Spec I O) (D : Type) (n : Nat) :=
  List (CAP.LEv sp D n)

/-- **Def. `def:strategy`** (Strategy).  "A strategy for a participant `p` is
a nondeterministic transition function: it maps each local history `λ` of
`p` to the set `θ_p(λ)` of output, commitment, and send events that `p` may
perform next.  Input and receive events are not chosen by the strategy: inputs
come from the environment and receives from matching sends."  Waiting needs no
separate case: histories are finite, and `CAP.Produced` never requires a next
event.

Lean (the `CC.CAP` system model): a strategy is the field `CAP.System.rule`,
a relation from a participant's number, its own initial input and its local
history to next events.  Local histories are taken with receives naming the
sender by number (`CAP.LEvN`, the erasure `CAP.LEv.erase` of
`CAP.LEv sp D n`), so a strategy does not see the participant set or other
participants' initial inputs.  Local events include commitment events
`CAP.LEvN.commitment γ`.  Its value on input and receive events is ignored:
`CAP.Allowed` always allows them. -/
abbrev «def:strategy» (sp : Spec I O) (D : Type) :=
  Nat → I → List (CAP.LEvN sp D) → CAP.LEvN sp D → Prop

/-- **Def. `def:system`** (System).  "A system consists of a commitment basis
`ℬ` and a strategy `θ_p` for each participant `p`, whose output and commitment
events apply only commitments from `ℬ`."

Lean: `CAP.System` (basis + strategies `rule`; `System.strat n init p` is
the strategy of participant `p` of `Fin n` on its local events) with
`System.CommitmentBasisRespecting`.  Its commitments are
`CAP.Commitment`, equivalent to `CC.Commitment` (`CC.Dist.toCAP`,
`CC.Dist.ofCAP`).  The library's `CAP.System` does not require basis respect;
`«def:system/restrict»` shows this loses nothing. -/
abbrev «def:system» (sp : Spec I O) (D : Type) :=
  {Sys : CAP.System sp D // Sys.CommitmentBasisRespecting}

/-- **Def. `def:produced-history`** (History of a system).  "A distributed
history is a *history of* a system, or is *produced* by it, when its input
events come from the environment, its receives match sends, and its output,
commitment, and send events are chosen by the participants' strategies."
Lean: `CAP.Produced Sys n init H`. -/
abbrev «def:produced-history» {sp : Spec I O} {D : Type} (Sys : CAP.System sp D)
    (n : Nat) (init : Fin n → I) (H : CAP.History sp D n) : Prop :=
  CAP.Produced Sys n init H

/-- Def. `def:produced-history`: "its input events come from the environment,
its receives match sends, and its output, commitment, and send events are
chosen by the participants' strategies."  For a basis-respecting system this is the library's `CAP.Produced`: every
event other than an input is permitted by the strategy at the local history
before it (`CAP.allowed_iff_stratAllowed`). -/
theorem «def:system/produced» {sp : Spec I O} {D : Type} (Sys : CAP.System sp D)
    (h : Sys.CommitmentBasisRespecting) (n : Nat) (init : Fin n → I) (H : CAP.History sp D n) :
    CAP.Produced Sys n init H ↔ ∀ p, CAP.Compliant (CAP.StratAllowed Sys n init p) (H p) :=
  ⟨fun hp p a e b hab => (CAP.allowed_iff_stratAllowed h n init p a e).1 (hp p a e b hab),
   fun hp p a e b hab => (CAP.allowed_iff_stratAllowed h n init p a e).2 (hp p a e b hab)⟩

/-- Def. `def:system`, generality: requiring the strategies to respect the
basis loses nothing.  Restricting any system's strategies to basis
commitments gives a basis-respecting system that allows exactly the same
events, hence produces the same histories. -/
theorem «def:system/restrict» {sp : Spec I O} {D : Type} (Sys : CAP.System sp D) :
    Sys.restrict.CommitmentBasisRespecting ∧
      ∀ n init p pre e, CAP.Allowed Sys.restrict n init p pre e ↔ CAP.Allowed Sys n init p pre e :=
  ⟨Sys.restrict_basisRespecting, Sys.restrict_allowed⟩

/-- After Def. `def:system`: "Coordination mechanisms are part of the system, not
of the spec: its strategies describe how participants use them, and its basis
records the commitments they can enforce.  A system's strategies select the
events of an actual execution; they need not realize every run the spec
permits.  Participants may behave differently; a replicated (SPMD) system is
the special case in which they share one strategy."
Lean: `CAP.System sp D` carries one specification `sp` and one basis; its
strategies `strat n init p` may differ by participant.  (A deployment,
`Deploy.Deployment sp n`, gives participant `p` a table `A p` inside `sp.P`;
see «sec:commitment-conflict/deployments».)
The system is the component `Components.Component.ofSystemOn Sys N` of `sp`,
with the system's basis and the participant runs of its produced histories as
admitted runs. -/
theorem «sec:systems/one-specification» {sp : Spec I O} {D : Type} (Sys : CAP.System sp D)
    (N : Nat → Prop) (location : Option Components.LocationForm) :
    (Components.Component.ofSystemOn Sys N location).basis =
        (fun c => Sys.basis (Dist.toCAP c)) ∧
      (∀ r, (Components.Component.ofSystemOn Sys N location).accepts r →
        SysExec (fun c => Sys.basis (Dist.toCAP c)) (canon sp r.input) r.events r.final) ∧
      ∀ (n : Nat) (Dp : Deploy.Deployment sp n) p k u, Dp.A p k u → sp.P k u :=
  ⟨rfl, fun r h => ((Components.Component.ofSystemOn Sys N location).sound r h).legal,
    fun _ Dp => Dp.sub⟩

/-- After Def. `def:system`: "Our model places no bound on the set of
participants, and a strategy has no way to enumerate them.  In general there is
no list of all participants, which Ameloot et al. call the `All`
relation. … A spec can include this knowledge as a modeling decision, by
fixing the list of all participants as part of the input in every row.  The
list is then explicit common knowledge, available to each participant's
strategy from its initial input."

Lean, first conjunct: a strategy (`CAP.System.rule`) sees a participant's
number, its own initial input and its local history with receives naming
senders by number, not the participant set: participants of `Fin n` and
`Fin n'` with the same number, initial input and erased local history are
allowed the same events.  Second conjunct: with the list of all participants
in the input (`QRef.AllInp`: the membership and the participants heard from),
an input that has heard from every listed participant has no proper extension
(`QRef.allInp_complete_maximal`).  That Ameloot et al. show a list of all
participants enlarges what a system can compute is cited. -/
theorem «sec:systems/all-relation» :
    (∀ {sp : Spec I O} {D : Type} (Sys : CAP.System sp D) {n n' : Nat}
      (init : Fin n → I) (init' : Fin n' → I) (p : Fin n) (p' : Fin n')
      (pre : List (CAP.LEv sp D n)) (pre' : List (CAP.LEv sp D n'))
      (e : CAP.LEv sp D n) (e' : CAP.LEv sp D n'),
      p.val = p'.val → init p = init' p' → pre.map CAP.LEv.erase = pre'.map CAP.LEv.erase →
        e.erase = e'.erase → (Sys.strat n init p pre e ↔ Sys.strat n' init' p' pre' e')) ∧
    (∀ {i j : QRef.AllInp}, i.Complete → i ≼ j → i = j) :=
  ⟨by
      intro _ _ Sys _ _ _ _ _ _ _ _ _ _ hp hi hpre he
      simp only [CAP.System.strat, hp, hi, hpre, he],
    QRef.allInp_complete_maximal⟩

  /-- **Def. commitment event** (`def:commitment-event`).  "A commitment event
  `apply(γ)` applies a nonempty sequence `γ = c₁⋯cₙ` of commitments, each
defined at the state its predecessors leave, and emits nothing."  After it:
"The sequence as a whole is itself a commitment.  Each row it removes was
removed by some step, and that step left no row at the same input that extends
the removed one.  Every row that remains at the end also remained after that
step, so the sequence as a whole removes no row that a remaining row extends.
Results stated for a single commitment therefore apply to commitment events as
well."

Lean: `SysStep B σ (.commitment γ) τ` (constructor `SysStep.commitment`: every
`c ∈ γ` is in `B`, `γ ≠ []`, and `ApplySeq γ σ τ`).  In the `CC.CAP` history
model the local event is `CAP.LEv.commitment γ`.  That the sequence as a whole
is a commitment is `«app:bases/composite-commitment»` (the composite is a
`Commitment`) and `«app:bases/composite-commitment-defined»`. -/
abbrev «def:commitment-event» {sp : Spec I O} (B : CommitmentBasis sp) (σ : State sp)
    (γ : List (Commitment sp)) (τ : State sp) : Prop :=
  SysStep B σ (.commitment γ) τ

/-- After Def. `def:commitment-event`: "A system applies its own commitments
only in commitment events.  A commitment event may precede an output event,
which then has less to remove.  The environment observes nothing from a
commitment event."  Lean: a commitment event is exactly a nonempty basis sequence applied in
order; it keeps the current input and only removes rows, and its erasure is
empty (`SEvent.erase (.commitment γ) = none`). -/
theorem «sec:systems/commitment-event-unobserved» {sp : Spec I O} {B : CommitmentBasis sp}
    {σ τ : State sp} {γ : List (Commitment sp)} :
    (SysStep B σ (.commitment γ) τ ↔ (∀ c ∈ γ, B c) ∧ γ ≠ [] ∧ ApplySeq γ σ τ) ∧
    (SysStep B σ (.commitment γ) τ → τ.cur = σ.cur ∧ ∀ k u, τ.R k u → σ.R k u) ∧
    (SEvent.commitment γ : SEvent sp).erase = none :=
  ⟨⟨fun h => by cases h with | commitment hb hne ha => exact ⟨hb, hne, ha⟩,
    fun ⟨hb, hne, ha⟩ => SysStep.commitment hb hne ha⟩,
   fun h => ⟨h.commitment_cur, h.sub⟩, rfl⟩

/-- After Def. `def:commitment-event`: "A commitment event may precede an
output event, which then has less to remove."  Lean: an old-style compound
step (commitments `γ` from the basis, then a legal output at the committed
state) is the commitment event followed by the output event; and an output
event after a commitment event removes only rows of the committed table. -/
theorem «sec:systems/commitment-then-output» {sp : Spec I O} {B : CommitmentBasis sp} :
    (∀ {σ σc τ : State sp} {γ : List (Commitment sp)} {o : O},
      (∀ c ∈ γ, B c) → ApplySeq γ σ σc → σc.R σc.cur o → Exposable σc o →
      τ.cur = σ.cur → τ.R = outputTable σc o →
      SysExec B σ ((if γ = [] then [] else [.commitment γ]) ++ [.output o]) τ) ∧
    (∀ {σc τ : State sp} {o : O}, SysStep B σc (.output o) τ →
      τ.R = outputTable σc o) :=
  ⟨fun hB hγ ho hleg hcur hR => split_output hB hγ ho hleg hcur hR,
   fun h => (containment h).2.2.2⟩

/-- Every output event of a system is the output event of §§2–3: the
steps `CanonStep` (under `B_P`, no commitment events) are exactly the steps
of §§2–3. -/
theorem «sec:systems/output-is-canonical-event» {sp : Spec I O} :
    (∀ (σ τ : State sp) (e : SEvent sp), CanonStep σ e τ →
      ∃ e' : Event I O, e.erase = some e' ∧ Step σ e' τ) ∧
    (∀ (σ τ : State sp) (e : Event I O), Step σ e τ →
      ∃ e' : SEvent sp, e'.erase = some e ∧ CanonStep σ e' τ) :=
  ⟨fun _ _ _ => canonStep_step, fun _ _ _ => step_canonStep⟩

/-- Def. `def:run-under-basis` together with Def. `def:system`: a
system's output event is a `Step σ (.output o) τ` of §§2–3, with `x_o` in the
basis when `o` is not legal.

Lean: in the `CC.CAP` history model an output event `out o` is exactly this
step (first conjunct, `CAP.kcap o` is `x_o`); erasure keeps `o` (second
conjunct). -/
theorem «sec:systems/system-histories» {sp : Spec I O} {B : CommitmentBasis sp} {σ τ : State sp}
    {o : O} :
    (SysStep B σ (.output o) τ ↔
      Step σ (.output o) τ ∧ (Exposable σ o ∨ B (Dist.ofCAP (CAP.kcap o)))) ∧
    (SEvent.output o : SEvent sp).erase = some (Event.output o : Event I O) :=
  ⟨Dist.sysStep_iff_CAP, rfl⟩

/-- Opener of §4.2: "Two-phase locking (2PL) orders transactions pairwise
through lock requests: when `B` waits for a lock `A` holds, `order(A,B)` fixes
`A` before `B` and nothing else.  Multiversion timestamp ordering (MVTO)
orders them totally through timestamp assignment: `stamp(B)` fixes `B` before
any transaction not yet stamped."  At the canonical state of
an input whose transactions `A`, `B`, `C` have each requested commit (Appendix
G's specification), no commitment of `ℬ_MVTO` has the effect of `order(A,B)`,
and no commitment of `ℬ_2PL` has the effect of `stamp(B)`. -/
theorem «sec:systems/bases-differ» {T K : Type} {A B C : T} {k : Txn.Partial.Inp T K}
    (h : Txn.Partial.Tri k A B C) :
    (∃ τ, (Txn.Partial.order A B).app (Txn.Partial.σ3 k) = some τ ∧
      ∀ c, Txn.Partial.basisMVTO c → c.app (Txn.Partial.σ3 k) ≠ some τ) ∧
    (∃ τ, (Txn.Partial.stamp B (fun _ => False)).app (Txn.Partial.σ3 k) = some τ ∧
      ∀ c, Txn.Partial.basis2PL c → c.app (Txn.Partial.σ3 k) ≠ some τ) :=
  CC.Paper.«app:cc-bases/bases-differ» h

/-- Fig. `fig:cc-commitments`: "2PL applies `order(A,B)` when `B` waits for a
lock that `A` holds, which leaves `C`'s position open (panel (h)).  MVTO
applies `stamp(B)` when `B` receives the first timestamp, which places `B`
first (panel (i))."  The caption: only complete rows without aborts or read results are
shown.  Among those, `order(A,B)` keeps exactly the rows with `A` before `B`,
and `stamp(B)` (no earlier stamps) exactly those with `B` first. -/
theorem «fig:cc-commitments» {T K : Type}
    {σ τ τ' : State (Txn.Partial.spec (T := T) (K := K) false)} {A B : T}
    {k : Txn.Partial.Inp T K} {c : Txn.Partial.ROut T K}
    (hp : Txn.Partial.Decides false k c.o) (hX : ∀ t, ¬ c.o.X t) (hA : k.mem A)
    (hB : k.mem B) :
    ((Txn.Partial.order A B).app σ = some τ → (τ.R k c ↔ σ.R k c ∧ c.o.lt A B)) ∧
    ((Txn.Partial.stamp B (fun _ => False)).app σ = some τ' →
      (τ'.R k c ↔ σ.R k c ∧ ∀ D, k.mem D → D ≠ B → c.o.lt B D)) :=
  ⟨fun h => CC.Paper.«app:cc-bases/fig-h» h hp hX hA hB,
   fun h => CC.Paper.«app:cc-bases/fig-i» h hp hX hB⟩

/-- "Both are commitments that leave some rows at the input."

Lean, for any commitment (in particular `Txn.Partial.order`, `Txn.Partial.stamp`): a
commitment keeps a row at the current input, so where it removes rows there it
chooses — some row is kept and no removed row is extended by it. -/
theorem «sec:systems/two-systems-two-commitments» {sp : Spec I O} (c : Commitment sp)
    {σ τ : State sp} (h : c.app σ = some τ) :
    (∃ w, τ.R σ.cur w) ∧
    ((∃ u, σ.R σ.cur u ∧ ¬ τ.R σ.cur u) →
      ∃ w, τ.R σ.cur w ∧ ∀ u, σ.R σ.cur u → ¬ τ.R σ.cur u → ¬ u ≼ w) := by
  obtain ⟨w, hw⟩ := commitment_preserves_current_fiber c h
  exact ⟨⟨w, hw⟩, fun _ => ⟨w, hw, fun u hu hnu => c.unsubsumed σ τ h _ u w hu hnu hw⟩⟩

/-- "… and neither is the canonical commitment `x_o` of an output."
At the canonical state of an input whose transactions `A`, `B`, `C` have each
requested commit (the specification of `app:cc-bases`), the results of
`order(A,B)` and `stamp(B)` are not the result of `x_o` for any output `o`. -/
theorem «sec:systems/neither-is-canonical-commitment» {T K : Type} {A B C : T} {k : Txn.Partial.Inp T K}
    (h : Txn.Partial.Tri k A B C) :
    (∀ τ, (Txn.Partial.order A B).app (Txn.Partial.σ3 k) = some τ →
      ∀ o, (canonicalCommitment o).app (Txn.Partial.σ3 k) ≠ some τ) ∧
    (∀ τ, (Txn.Partial.stamp B (fun _ => False)).app (Txn.Partial.σ3 k) = some τ →
      ∀ o, (canonicalCommitment o).app (Txn.Partial.σ3 k) ≠ some τ) :=
  Txn.Partial.neither_is_canonical_commitment h

/-- After Def. `def:run-under-basis`: "A canonical run is then a run under the
basis of all canonical commitments that contains no commitment event."  Lean:
`RunUnder B es τ`; the correspondence with canonical runs is
`«def:run-under-basis/canonical-runs-are-runs»` (Def. `def:run-under-basis`
itself is `«def:run-under-basis»`, kept in `Paper/AppC_CommitmentBases.lean`). -/
abbrev «sec:systems/run-under-basis» {sp : Spec I O} (B : CommitmentBasis sp) (es : List (SEvent sp))
    (τ : State sp) : Prop :=
  RunUnder B es τ

/-- *Observable equivalence.*  "Let `ρ` be a run of a system for a spec `𝒮`, under any commitment basis.
Removing the commitment events from `ρ` gives a canonical run of `𝒮`
(Definition run) that is observably equivalent to `ρ`: the two accept the same
inputs and emit the same outputs, and after each event the canonical run keeps
every row that `ρ` keeps."  Proof sketch:
"Commitment events only remove rows, so dropping them can only keep more.  An
input or output event applied to a larger table keeps a larger table, and the
canonical run can perform it because the rows of `ρ` are among its own."

Lean: `«lem:canonical-equivalent»`; `Lockstep` records the per-event
containment (a commitment event of the original is matched by no canonical
event), and `SEvent.erase (.commitment γ) = none`, so commitment events
disappear from the erasure `es.filterMap SEvent.erase`. -/
theorem «sec:systems/canonical-equivalent» {sp : Spec I O} {B : CommitmentBasis sp} {i : I}
    {es : List (SEvent sp)} {ρ : State sp} (h : SysExec B (canon sp i) es ρ) :
    ∃ es' ρ', Lockstep B (canon sp i) es ρ (canon sp i) es' ρ' ∧
      es.filterMap SEvent.erase = es'.filterMap SEvent.erase ∧
      Exec (canon sp i) (es.filterMap SEvent.erase) ρ' ∧
      ρ'.cur = ρ.cur ∧ (∀ k u, ρ.R k u → ρ'.R k u) :=
    canonical_equivalent h

/-- *Canonical runs suffice*, example.  "To illustrate the lemma, consider 2PL
on three transactions `A`, `B`, `C` that have each issued their operations and
requested commit, where `B` waits for a lock that `A` holds.  When `B` begins
to wait, 2PL applies `order(A,B)` in a commitment event, before any output,
and removes every row that places `B` before `A`.  The canonical run drops that
event and keeps those rows for now.  Suppose 2PL fixes the orders `(A,C)` and
`(C,B)` in later commitment events and emits `[A,C,B]`.  The canonical run
emits `[A,C,B]` directly, and its output event applies the canonical
commitment of `[A,C,B]`, which removes every row whose output does not extend
`[A,C,B]`.  Those include every row 2PL removed earlier, since `[A,C,B]`
contains each order 2PL fixed.  After the output both runs keep the same rows."
Next paragraph: "So the canonical commitment of an output makes, all at once and
at output time, the decisions a system may have spread over earlier commitment
events.  A system can decide earlier than its outputs require, but the
commitments those outputs require are the same."

Lean applies the later commitments as one commitment event (a sequence of
commitments is itself a commitment, Def. `def:commitment-event`), together with
the three `TxCommit`s.

Lean (`CC.Txn.Partial.CommitEx.example_commitment_event_ABC`), at any input `k`
whose transactions `A`, `B`, `C` have each issued their operations and requested
commit; rows are serial orders without aborts or reads:
(a) the commitment event `apply(order(A,B))` is a legal `B_2PL` step from
the canonical state `σ₀` to `σ₁`; `σ₁` keeps exactly the rows of `σ₀` with a
complete output extension in `σ₀` that does not commit `B` before `A` (aborting `A`
or `B` counts), so it keeps `[A,B,C]` and removes `[B,A,C]`;
(b) the canonical run stays at `σ₀`, which has `[B,A,C]`;
(c) 2PL's commitment event
`apply(TxCommit(A),TxCommit(B),TxCommit(C),order(A,C),order(C,B))` is a legal
`B_2PL` step from `σ₁` to `σ₂`, after which `[A,C,B]` is a legal output and
`output([A,C,B])` is a legal `B_2PL` step (the three `TxCommit`s alone do not
make it legal); the canonical run can emit `[A,C,B]` because that row was
present at `σ₀`.  Every row it retains afterward extends
`[A,C,B]`, hence satisfies those five commitments and the earlier `order(A,B)`;
(d) the canonical final table is therefore contained in 2PL's, while Observable
Equivalence gives the reverse containment.  The two runs end at the same
state and form a `Lockstep` pair whose commitment events are matched by no
canonical event. -/
theorem «sec:systems/canonical-example» {T K : Type} {A B C : T} {k : Txn.Partial.Inp T K}
    (h : Txn.Partial.Tri k A B C) :
    let σ0 := Txn.Partial.σ3 k
    let o2 := Txn.Partial.CommitEx.o2 (K := K) A B C
    let γ2 := Txn.Partial.CommitEx.γ2 (K := K) A B C
    let row := fun (l : List T) => Txn.Partial.full (K := K) (Txn.Partial.mk l fun _ => False)
    ∃ σ1 σ2 τ2 τ2' : State (Txn.Partial.spec (T := T) (K := K) false),
      -- (a)
      SysStep Txn.Partial.basis2PL σ0 (.commitment [Txn.Partial.order A B]) σ1 ∧ σ1.cur = k ∧
      (∀ k' w, σ1.R k' w ↔ σ0.R k' w ∧
        ∃ c, σ0.R k' c ∧ Txn.Partial.Decides false k' c.o ∧ w ≼ c ∧ ¬ c.o.lt B A) ∧
      σ1.R k (row [A, B, C]) ∧ ¬ σ1.R k (row [B, A, C]) ∧
      -- (b)
      σ0.R k (row [B, A, C]) ∧
      -- (c)
      SysStep Txn.Partial.basis2PL σ1 (.commitment γ2) σ2 ∧ Exposable σ2 o2 ∧
      SysStep Txn.Partial.basis2PL σ2 (.output o2) τ2 ∧
      (¬ ∃ ρ, SysStep Txn.Partial.basis2PL σ1
        (.commitment [Txn.Partial.commit A, Txn.Partial.commit B, Txn.Partial.commit C]) ρ ∧
        Exposable ρ o2) ∧
      CanonStep σ0 (.output o2) τ2' ∧
      -- (d)
      τ2 = τ2' ∧
      Lockstep Txn.Partial.basis2PL σ0
        [.commitment [Txn.Partial.order A B], .commitment γ2, .output o2] τ2
        σ0 [.output o2] τ2' :=
  Txn.Partial.CommitEx.example_commitment_event_ABC h


/-- §`sec:systems`, end of *Observable equivalence*: "The CALM and CAP
criteria are about specs and their canonical runs.  A system with no
commitment events inherits their confluence directly, since its runs are
canonical runs.  A system with commitments of its own keeps at most the rows of
its canonical runs, and its confluence depends on which rows those commitments
remove."

Lean: "keeps at most the rows" is the table containment of Lemma
`lem:canonical-equivalent`; how the confluence depends on the removed rows is
Prop. `prop:system-confluence`. -/
theorem «sec:systems/at-most-the-rows» {sp : Spec I O} {B : CommitmentBasis sp} {i : I}
    {es : List (SEvent sp)} {ρ ρh : State sp} (h : SysExec B (canon sp i) es ρ)
    (hc : Exec (canon sp i) (es.filterMap SEvent.erase) ρh) :
    ∀ k u, ρ.R k u → ρh.R k u :=
  fun k u hu => ((Dist.table_decomp h hc k u).1 hu).1

/-- §`sec:commitment-conflict`, before Prop. `prop:system-confluence`: "The
registrar shows how a system's own commitment can block a confluence the spec
allows: once it closes the polls at `ab_`, it can never reach a common state
with a canonical run that accepts `aba` and emits `a`.  To see exactly which
rows a system gives up, we compare a run with its canonical run (Lemma
canonical-equivalent).  An input or output event tests each row the same way in
both runs, so only the system's commitment events remove more.  For a run `ρ`
under a basis whose canonical run ends at `(i, R̂)`, let `Δ(ρ)` be the rows of
`R̂` that a commitment event of `ρ` removed."

Lean: `Dist.Removed B σ es k u` says that a commitment event of the run `es`
from `σ` under `B` removed `(k,u)`; `Δ(ρ)` is the rows of the canonical final
table `ρh` for which it holds. -/
def «sec:commitment-conflict/delta» {sp : Spec I O} (B : CommitmentBasis sp) (σ : State sp)
    (es : List (SEvent sp)) (ρh : State sp) : I → O → Prop :=
  fun k u => ρh.R k u ∧ Dist.Removed B σ es k u

/-- **Proposition `prop:system-confluence`** (System confluence).  "Let
`ρ_1,…,ρ_n` be runs under any commitment bases, where `ρ_r` ends at
`(i_r,R_r)` and its canonical run ends at `(i_r,R̂_r)`.  (1) `R_r = R̂_r \ Δ(ρ_r)`.
(2) Let `k` be a common input extension of `i_1,…,i_n`.  The runs are
confluent at `k`, by continuations whose output and commitment events may apply
any commitments, if and only if some row at `k` lies in every `R̂_r` and in no
`Δ(ρ_r)`."

Lean: the family is indexed by `Fin m`; run `r` is under basis `B r` from
`σ_P(i r)` with events `es r`, and its canonical run is the erasure, ending at
`ρh r`.  The first conjunct says the canonical run ends at the same current
input; the second is (1); the third is (2), with continuations under any
bases `B'`. -/
theorem «prop:system-confluence» {sp : Spec I O} {m : Nat} (B : Fin m → CommitmentBasis sp)
    (i : Fin m → I) (es : Fin m → List (SEvent sp)) (ρ ρh : Fin m → State sp)
    (hrun : ∀ r, SysExec (B r) (canon sp (i r)) (es r) (ρ r))
    (hcan : ∀ r, Exec (canon sp (i r)) ((es r).filterMap SEvent.erase) (ρh r)) :
    (∀ r, (ρh r).cur = (ρ r).cur) ∧
    (∀ r k u, (ρ r).R k u ↔ (ρh r).R k u ∧ ¬ Dist.Removed (B r) (canon sp (i r)) (es r) k u) ∧
    ∀ k, (∀ r, (ρ r).cur ≼ k) →
      ((∃ τ : State sp, τ.cur = k ∧ ∀ r, ∃ (B' : CommitmentBasis sp) (es' : List (SEvent sp)),
          SysExec B' (ρ r) es' τ) ↔
        ∃ u, sp.P k u ∧ ∀ r, (ρh r).R k u ∧ ¬ Dist.Removed (B r) (canon sp (i r)) (es r) k u) :=
  Dist.system_confluence B i es ρ ρh hrun hcan

/-- Prop. `prop:system-confluence`, proof sketch: "(1) A row of `R̂_r` passes
every input and output event of `ρ_r`, so only a commitment event can remove
it.  (2) By part (1), the condition says some row at `k` lies in every `R_r`.
First assume the runs are confluent at `k`.  A common state at `k` has a row at
`k`, and since rows are never added, that row lies in every `R_r`.  Now assume
`(k,u)` lies in every `R_r`.  Then `input(k)`, `output(u)`, and a commitment
event that removes every row except `(k,u)` and the rows at `k` with outputs
equivalent to `u` bring each run to the same state, so the runs are confluent
at `k`."  (The final event is a commitment:
after `output(u)` every other row at `k` extends `u` and differs from it, so
none is extended by `(k,u)`; this is checked in Lean, not stated in the
sketch.)

Lean: the common survivor test for states reached under any bases, assuming only that
their rows at each input are closed under equivalent permitted outputs
(`Dist.EqClosed`, true of every state of a run under a basis,
`Dist.sysExec_eqClosed_canon`, and of every state when the output order is
antisymmetric): states whose current inputs lie below `k` reach a common state
at `k`, by events under any bases, iff some row at `k` survives in all of them.
The common state is `Dist.single k u`, reached with the commitment
`Dist.keepOnly k u` (`Dist.reach_single`). -/
theorem «prop:system-confluence/survivor» {sp : Spec I O} (fam : List (State sp)) (k : I)
    (hk : ∀ σ ∈ fam, σ.cur ≼ k) (hcl : ∀ σ ∈ fam, Dist.EqClosed σ) :
    Dist.SysConfluentAt fam k ↔ ∃ u, sp.P k u ∧ ∀ σ ∈ fam, σ.R k u :=
  Dist.sysConfluentAt_iff fam k hk hcl

/-- §`sec:commitment-conflict`, after Prop. `prop:system-confluence`: "The
same test applies to a consistent cut of a history, with one run per
participant.  A continuation that adds events at each participant separately,
with no messages, brings the cut to a common state exactly when those runs
reach it (Section distributed-consistency)."

Lean: in the history model of `CC.CAP` (where a continuation's events may
apply any commitments, as in Partition Consistency), a consistent cut of a
well-formed history whose current inputs lie below `k` is confluent at `k`
(`CAP.ConfluentCut`) iff some row at `k` lies in every participant's canonical
table and was removed by no commitment event of that participant's run
(each participant run read as a run under the full basis, `Deploy.toS`).  The
continuation built adds receive-free events at each participant. -/
theorem «prop:system-confluence/cut» {sp : Spec I O} {D : Type} {n : Nat}
    {init : Fin n → I} {H : CAP.History sp D n} {c : Fin n → Nat}
    (hwf : CAP.WF init H) (hcut : CAP.IsCut H c) {k : I}
    (hk : ∀ p σ, CAP.LRun (canon sp (init p)) ((H p).take (c p)) σ → σ.cur ≼ k)
    (ρh : Fin n → State sp)
    (hcan : ∀ p, Exec (canon sp (init p))
      ((Deploy.toS ((H p).take (c p))).filterMap SEvent.erase) (ρh p)) :
    (CAP.ConfluentCut init H c k ↔
      ∃ u, sp.P k u ∧ ∀ p σ, CAP.LRun (canon sp (init p)) ((H p).take (c p)) σ → σ.R k u) ∧
    (CAP.ConfluentCut init H c k ↔
      ∃ u, sp.P k u ∧ ∀ p, (ρh p).R k u ∧
        ¬ Dist.Removed (fun _ => True) (canon sp (init p)) (Deploy.toS ((H p).take (c p))) k u) :=
  ⟨Dist.confluentCut_iff hwf hcut hk, Dist.cut_confluence hwf hcut hk ρh hcan⟩

/-- §`sec:commitment-conflict`: "For the registrar, closing the polls at `ab_`
puts in `Δ` every row with a late ballot, such as `(aba,a)` and `(abb,b)`.  Its
table then has no row at `aba`, so no family of runs that includes it is
confluent at `aba`."

Lean: the registrar's run from `σ_P(ab_)` (`apply([closePolls])`, then
`output(⊥)`); its canonical run is `output(⊥)`.  The rows of the canonical
table removed by the commitment event are exactly `(aba, a)` and `(abb, b)`,
the rows with a late ballot; its own table, panel (d), has no row at `aba`; and
by Prop. `prop:system-confluence` no family containing it is confluent at
`aba`. -/
theorem «sec:commitment-conflict/registrar» (B : CommitmentBasis CALM.elec)
    (hB : B Figures.closePolls) (ρh : State CALM.elec)
    (hρh : Exec (canon CALM.elec CALM.bab) [.output .bot] ρh) :
    (∀ k o, (ρh.R k o ∧ Dist.Removed B (canon CALM.elec CALM.bab)
        [.commitment [Figures.closePolls], .output .bot] k o) ↔
      ((k = CALM.baba ∧ o = .win .a) ∨ (k = Figures.Elec.babb ∧ o = .win .b))) ∧
    (∀ o, ¬ Figures.Elec.panelD.R CALM.baba o) ∧
    ∀ fam : List (State CALM.elec), Figures.Elec.panelD ∈ fam →
      ¬ Dist.SysConfluentAt fam CALM.baba := by
  obtain ⟨h1, h2⟩ := Dist.registrar_delta B hB ρh hρh
  refine ⟨h1, h2, fun fam hm ⟨τ, hτ, hall⟩ => ?_⟩
  obtain ⟨u, hu⟩ := τ.hasCur
  rw [hτ] at hu
  obtain ⟨B', es', hx⟩ := hall _ hm
  exact h2 u (hx.sub _ u hu)

/-- §`sec:commitment-conflict`, the system's own continuations: "Proposition
system-confluence asks whether a common state can be reached by any
continuations, not whether the system's own strategy would reach it.  The two
agree when, from each final state, the strategy can accept `k` and then emit
any output whose row at `k` remains in its table."

Lean: `Can σ u` says that the system can continue from `σ` to input `k` and
emit `u` there; any such continuation is a run under some basis that ends with
`output(u)` at `k` (`hsound`).  Under the stated assumption (`hcomplete`), a
common such `u` exists iff some row at `k` survives in every table (first
conjunct).  A surviving row extends every output the run emitted (second
conjunct, for a run under any basis from `σ_P(i)`). -/
theorem «sec:commitment-conflict/own» {sp : Spec I O} (fam : List (State sp)) (k : I)
    (Can : State sp → O → Prop)
    (hsound : ∀ σ u, Can σ u → ∃ (B : CommitmentBasis sp) (es : List (SEvent sp)) (τ : State sp),
      SysExec B σ (es ++ [.output u]) τ ∧ τ.cur = k)
    (hcomplete : ∀ σ ∈ fam, ∀ u, σ.R k u → Can σ u) :
    ((∃ u, ∀ σ ∈ fam, Can σ u) ↔ ∃ u, ∀ σ ∈ fam, σ.R k u) ∧
    ∀ {B : CommitmentBasis sp} {i : I} {es : List (SEvent sp)} {ρ : State sp},
      SysExec B (canon sp i) es ρ → ∀ {u : O}, ρ.R k u →
        ∀ o ∈ outs (es.filterMap SEvent.erase), o ≼ u :=
  ⟨Dist.own_iff fam k Can hsound hcomplete, fun h _ hu => Dist.surviving_row_extends h hu⟩

/-- §`sec:commitment-conflict`: "A strategy that refuses such an output breaks
this agreement.  Suppose the registrar, instead of applying the poll-closing
commitment when it emits `⊥` at `ab_`, never announces a winner after `ab_`,
although the spec allows it.  Its table still has the row `(aba,a)` and its
`Δ` is empty, so the test finds a row it shares with a canonical run that
accepts `aba` and emits `a`.  But the registrar never emits `a`, so its own
continuations cannot reach that state."

Lean: the registrar's run from `σ_P(ab_)` that emits `⊥` with no commitment
event removes no row by commitment and keeps `(aba, a)`; a canonical run from
the same state accepts `aba` and emits `a`, and the two pass the common survivor test
at `aba`.  That the strategy never announces a winner after `ab_` is the
example's description of the strategy (`Dist.registrar_silent`). -/
theorem «sec:commitment-conflict/silent-registrar» :
    ∃ ρ τ : State CALM.elec,
      SysExec (fun _ => True) (canon CALM.elec CALM.bab) [.output .bot] ρ ∧
      (∀ k o, ¬ Dist.Removed (fun _ => True) (canon CALM.elec CALM.bab) [.output .bot] k o) ∧
      ρ.R CALM.baba (.win .a) ∧
      Exec (canon CALM.elec CALM.bab) [.input CALM.baba, .output (.win .a)] τ ∧
      Dist.SysConfluentAt [ρ, τ] CALM.baba :=
  Dist.registrar_silent

/-- §`sec:commitment-conflict`, before Prop. `prop:commitment-conflict`:
"Proposition system-confluence has a simple special case: two runs, one of
which removes a row by a commitment while the other emits that row's output."
The proof sketch of Prop. `prop:commitment-conflict`: "After `output(x)`, every
row at `k` in the second run extends `x`.  The commitment removed `(k,x)` and
left no row at `k` that extends `x` (Definition commitment), so no such row
remains in the first run's table.  No row at `k` survives in both runs, and by
Proposition system-confluence they are not confluent at `k`."

Lean: derived from the common survivor test for states under any bases
(Prop. `prop:system-confluence`, (2)), with continuations that may apply any
commitments. -/
theorem «prop:commitment-conflict/from-system-confluence» {sp : Spec I O}
    {c : Commitment sp} {σ σc σ' τ0 τ : State sp} {k : I} {x : O} {B' : CommitmentBasis sp}
    (happ : c.app σ = some σc) (hx : σ.R k x) (hnx : ¬ σc.R k x)
    (hsub : ∀ k w, σ'.R k w → σc.R k w) (hk : σ'.cur ≼ k)
    (h2 : SysExec B' τ0 [.input k, .output x] τ) :
    ¬ Dist.SysConfluentAt [σ', τ] k :=
  Dist.commitment_conflict_of_system_confluence happ hx hnx hsub hk h2

/-- **Proposition `prop:commitment-conflict`** (Commitment conflict).  The
proposition: "Let a run under some commitment basis
from `σ_P(i)` apply a commitment that removes the row `(k,x)`, and let a run
under any commitment basis from `σ_P(i)` issue `input(k)` followed by
`output(x)`.  These two runs *conflict*: they are not confluent at `k`."  Proof
sketch: "After `output(x)`, every row at `k` in the second run extends `x`.
The commitment removed `(k,x)` and left no row at `k` in the first run's table
that extends `x` (Definition `def:commitment`), and later events only remove
rows, so no row at `k` survives in both runs.  By Proposition
`prop:system-confluence` they are not confluent at `k`."

Lean: the first run is a run under any basis `B` reaching `σ`, where the
commitment `c` takes `σ` to `σc` and removes `(k,x)`.  The first run's final
state `σ'` may be any state whose rows lie within `σc`'s (for instance, after
the rest of an output event or later events).  First conjunct: a canonical
second run exists, and the two final states are not `ConfluentAt k`.  Second
conjunct: the same holds for the second run under any basis `B'`. -/
theorem «prop:commitment-conflict» {sp : Spec I O} {B : CommitmentBasis sp}
    {i k : I} {x : O} {es : List (SEvent sp)} {σ σc σ' : State sp} {c : Commitment sp}
    (hrun : SysExec B (canon sp i) es σ) (happ : c.app σ = some σc)
    (hx : σ.R k x) (hnx : ¬ σc.R k x) (hsub : ∀ k w, σ'.R k w → σc.R k w) :
    (∃ τ : State sp, Exec (canon sp i) [.input k, .output x] τ ∧ τ.cur = k ∧
      ¬ ConfluentAt [σ', τ] k) ∧
    (∀ (B' : CommitmentBasis sp) (τ : State sp),
      SysExec B' (canon sp i) [.input k, .output x] τ → ¬ ConfluentAt [σ', τ] k) := by
  have hgen : ∀ (B' : CommitmentBasis sp) (τ : State sp),
      SysExec B' (canon sp i) [.input k, .output x] τ → ¬ ConfluentAt [σ', τ] k := by
    intro B' τ hex
    have href : ∀ w, τ.R k w → x ≼ w := by
      intro w hw
      cases hex with
      | cons s1 h2 =>
        cases h2 with
        | cons s2 h3 =>
          cases h3 with
          | nil =>
            cases s1 with
            | input hs1 =>
              cases s2 with
              | output hs2 _ =>
                cases hs2 with
                | output _ _ _ _ hR =>
                  rw [hR] at hw
                  exact hw.2
    rintro ⟨ρ, hρ, hall⟩
    obtain ⟨w, hw⟩ := ρ.hasCur
    rw [hρ] at hw
    have h1 := reach_sub (hall σ' (by simp)) k w hw
    have h2 := reach_sub (hall τ (by simp)) k w hw
    exact (c.unsubsumed σ σc happ k x w hx hnx (hsub k w h1)) (href w h2)
  refine ⟨?_, hgen⟩
  have hik : i ≼ k := (hrun.sub k x hx).2
  obtain ⟨τ, hex, hcur⟩ := CAP.canonical_run_contradicts hik (σ.sub k x hx)
  have href : ∀ w, τ.R k w → x ≼ w := by
    intro w hw
    cases hex with
    | cons _ h2 =>
      cases h2 with
      | cons s2 h3 =>
        cases h3 with
        | nil =>
          cases s2 with
          | output _ _ _ _ hR =>
            rw [hR] at hw
            exact hw.2
  refine ⟨τ, hex, hcur, ?_⟩
  rintro ⟨ρ, hρ, hall⟩
  obtain ⟨w, hw⟩ := ρ.hasCur
  rw [hρ] at hw
  have h1 := reach_sub (hall σ' (by simp)) k w hw
  have h2 := reach_sub (hall τ (by simp)) k w hw
  exact (c.unsubsumed σ σc happ k x w hx hnx (hsub k w h1)) (href w h2)

/-- Supporting form of Prop. `prop:commitment-conflict`: the second run exists.
Every commitment applied in a run from `σ_P(i)` removes some row `(k,x)`, and
the canonical run `input(k) output(x)` from `σ_P(i)` reaches current input `k`. -/
theorem «prop:commitment-conflict/second-run» {sp : Spec I O} {B : CommitmentBasis sp}
    {i : I} {es : List (SEvent sp)} {σ τ : State sp} {c : Commitment sp}
    (hrun : SysExec B (canon sp i) es σ) (happ : c.app σ = some τ) :
    ∃ k x ρ, σ.R k x ∧ ¬ τ.R k x ∧
      Exec (canon sp i) [.input k, .output x] ρ ∧ ρ.cur = k := by
  obtain ⟨k, x, hx, hnx⟩ := c.removes σ τ happ
  have hik : i ≼ k := (hrun.sub k x hx).2
  obtain ⟨ρ, he, hc⟩ := CAP.canonical_run_contradicts hik (σ.sub k x hx)
  exact ⟨k, x, ρ, hx, hnx, he, hc⟩

/-- Supporting form: from `σ_P(i)` with `i ≼ k`, the canonical run
`input(k) output(x)` reaches current input `k` for any `x ∈ P(k)`. -/
theorem «prop:commitment-conflict/canonical-run» {sp : Spec I O} {i k : I} {x : O}
    (hik : i ≼ k) (hx : sp.P k x) :
    ∃ τ : State sp, Exec (canon sp i) [.input k, .output x] τ ∧ τ.cur = k :=
  CAP.canonical_run_contradicts hik hx

/-- General form of Prop. `prop:commitment-conflict`.  Let a commitment take
`σ` to `σc`, and let `τ` either have only rows at `k` extending a removed
output `x`, or have current input `k` when the commitment emptied the fiber at
`k` (`CommitmentContradictsAt σ σc τ k`).  Then no state with current input `k`
is reachable from both, even when the two continuations use arbitrary,
independent bases. -/
theorem «prop:commitment-conflict/general» {sp : Spec I O}
      {B1 B2 : CommitmentBasis sp} {c : Commitment sp} {σ σc τ : State sp} {k : I}
      (happ : c.app σ = some σc) (hcontra : Dist.CommitmentContradictsAt σ σc τ k) :
      ¬ ∃ ρ : State sp, ρ.cur = k ∧
          (∃ es, SysExec B1 σc es ρ) ∧ (∃ es, SysExec B2 τ es ρ) :=
    Dist.commitment_contradiction_sysExec happ hcontra

  /-- Prop. `prop:commitment-conflict`, with continuations in the
  transition system of Sections 2--3. -/
theorem «prop:commitment-conflict/reach-general» {sp : Spec I O}
      {c : Commitment sp} {σ σc τ : State sp} {k : I}
      (happ : c.app σ = some σc) (hcontra : Dist.CommitmentContradictsAt σ σc τ k) :
      ¬ ∃ ρ : State sp, ρ.cur = k ∧ Reach σc ρ ∧ Reach τ ρ :=
    Dist.commitment_contradiction_reach happ hcontra

  /-- Supporting output-only form of Prop. `prop:commitment-conflict`.
under different bases. -/
theorem «prop:commitment-conflict/any-bases» {sp : Spec I O}
    {B B' B1 B2 : CommitmentBasis sp} {σ σ' t : State sp} {o x : O}
    (h1 : SysStep B σ (.output o) σ') (hno : ∀ w, σ'.R σ.cur w → ¬ x ≼ w)
    (h2 : SysStep B' σ (.output x) t) :
    ¬ ∃ ρ : State sp, ρ.cur = σ.cur ∧
        (∃ es, SysExec B1 σ' es ρ) ∧ (∃ es, SysExec B2 t es ρ) :=
  Dist.conflicting_outputs2 h1 hno h2

/-- Prop. `prop:commitment-conflict`, with continuations in the
transition system of §§2–3. -/
theorem «prop:commitment-conflict/reach» {sp : Spec I O} {B B' : CommitmentBasis sp}
    {σ σ' t : State sp} {o x : O}
    (h1 : SysStep B σ (.output o) σ') (hno : ∀ w, σ'.R σ.cur w → ¬ x ≼ w)
    (h2 : SysStep B' σ (.output x) t) :
    ¬ ∃ ρ : State sp, ρ.cur = σ.cur ∧ Reach σ' ρ ∧ Reach t ρ :=
  conflicting_outputs_reach h1 hno h2

/-- Prop. `prop:commitment-conflict` with the first event any
event, in particular a commitment event `apply(γ)`: "let one run perform an
output or commitment event after which no output at `i` extends `x`".

Lean: for any event `e` taking `σ` to `σ'` with no output at `i` extending `x`,
and `output(x)` taking `σ` to `t`, no state with current input `i` is
reachable from both, under any bases or in the transition system of §§2–3; if
`e` is an output event `output(o)`, then `o` is not legal, so `e` applies
`x_o`; if `e` is a commitment event, its sequence is nonempty. -/
theorem «prop:commitment-conflict/any-event» {sp : Spec I O}
    {B B' B1 B2 : CommitmentBasis sp} {σ σ' t : State sp} {e : SEvent sp}
    {x : O}
    (h1 : SysStep B σ e σ') (hno : ∀ w, σ'.R σ.cur w → ¬ x ≼ w)
    (h2 : SysStep B' σ (.output x) t) :
    (∀ o, e = .output o → ¬ Exposable σ o) ∧ (∀ γ, e = .commitment γ → γ ≠ []) ∧
    (¬ ∃ ρ : State sp, ρ.cur = σ.cur ∧
        (∃ es, SysExec B1 σ' es ρ) ∧ (∃ es, SysExec B2 t es ρ)) ∧
    ¬ ∃ ρ : State sp, ρ.cur = σ.cur ∧ Reach σ' ρ ∧ Reach t ρ :=
  let h := Dist.conflicting_events (B1 := B1) (B2 := B2) h1 hno h2
  ⟨h.1, h.2.1, h.2.2, Dist.conflicting_events_reach h1 hno h2⟩

/-- §`sec:commitment-conflict`, after Prop. `prop:commitment-conflict`:
"Within one participant's run, the commitment already prevents the conflict:
once `(k,x)` is removed, that run can no longer emit `x` at `k`.  The conflict
matters when the other run belongs to a different participant of the same
history.  A system then has two ways to avoid it: its participants coordinate
before one of them makes the choice, or only one participant is ever allowed to
make it."  Paragraph "Deployments": "A deployment records the second option: it
fixes, for each participant, which outputs it may emit at which inputs.  If
every participant may emit every output, two conflicting runs can occur at
participants that have not heard from each other.  If each choice has a single
owner, they cannot, and the owner can make the choice without coordinating with
anyone (Appendix `app:deployment`)."  The first sentence (a removed row's output
can no longer be emitted at its input) is the output event's precondition
`σ.R σ.cur o` (`Step.output`); the third and fourth describe options and make
no claim.

Lean (`Deploy`, `app:deployment`).  First conjunct (every participant may emit every output): with
at least two participants and the deployment that lets every participant emit
every row, monotonicity across partitions is Lifted Monotonicity, so any two
conflicting rows can be emitted by different participants.  Second conjunct
(a single owner): under the deployment in which one participant may emit every row
and the other none (`Deploy.leadD`), the spec with two incomparable outputs at
every input is monotone across partitions although it does not satisfy Lifted
Monotonicity. -/
theorem «sec:commitment-conflict/deployments» :
    (∀ {I O : Type} [PO I] [PO O] {sp : Spec I O} {n : Nat}, 2 ≤ n →
      ∀ Dp : Deploy.Deployment sp n, (∀ p, Dp.A p = sp.P) →
        (Deploy.MonoAcrossPartitions Dp ↔ sp.LiftedMono)) ∧
    (∀ {I : Type} [PO I], Deploy.MonoAcrossPartitions (Deploy.leadD I) ∧
      ∀ i : I, ¬ (Deploy.leadSpec I).LiftedMono) :=
  ⟨fun hn Dp hA => Deploy.full_deployment_iff hn Dp hA,
   fun {_} _ => ⟨Deploy.lead_monoAcross, Deploy.lead_not_liftedMono⟩⟩

/-- Paragraph "Locks in a shared-nothing database": "Consider a database
partitioned by key, with each key owned and locked by one participant.
Choosing an order of two transactions on one key requires a commitment, but
only the key's owner can make that choice, so the two possible orders can never
be chosen by different participants.  A transaction spanning two keys is different:
each owner orders its own part, and the two owners can order the same pair
oppositely.  They must agree on one order."

Lean (`CAP/Coordination.lean`, `CAP.ordSpec`: one input, outputs
`undecided ≼ A before B, B before A`).  First conjunct: emitting an order is a
commitment (it is not legal at the canonical state).  Second: when only the
owner (participant `0`) may choose an order (`CAP.ownerSys`), no history has
another participant contradict its choice (`CoordinationFreeH`).  Third: when
two participants each order the pair (`CAP.twoOwnerSys`, the two owners of a
transaction spanning two keys), some history has one order the pair against
the other's choice, so they must agree. -/
theorem «sec:commitment-conflict/shared-nothing» (D : Type) :
    ¬ Exposable (canon CAP.ordSpec ()) .ab ∧ (CAP.ownerSys D).CoordinationFreeH ∧
      ¬ (CAP.twoOwnerSys D).CoordinationFreeH :=
  ⟨CAP.ordSpec_ab_not_exposable, CAP.ownerSys_coordinationFreeH D,
    CAP.twoOwnerSys_not_coordinationFreeH D⟩

/-- Paragraph "Locks in a shared-nothing database": two-phase commit combines
local prepares with the coordinator's monotone decision whether all owners
prepared.

  Lean, for the decision (`CAP/TwoPhaseCommit.lean`): inputs record the votes
  of `n` fixed participants (`none` until received; a received vote does not
  change), outputs are `undecided ≼ commit, abort`, and `P` aborts on a no vote,
  commits when all voted yes, and is undecided otherwise.  This is a monotone
  function, hence consistent.  Every decision at a commitment-free reachable
  state is exposable, so its output event is available under the empty basis:
  the decision step itself applies no commitment.  The prepare half belongs to the owners'
  specifications; messages, logging, and blocking are not modeled here. -/
theorem «sec:commitment-conflict/two-phase-commit» (n : Nat) :
      (CAP.voteSpec n).Functional ∧ (CAP.voteSpec n).MonotoneF ∧ (CAP.voteSpec n).Consistent ∧
        (∀ τ : State (CAP.voteSpec n), ReachableCF τ → ∀ d,
          ∀ hd : τ.R τ.cur d, Exposable τ d ∧
            SysStep (fun _ => False) τ (.output d) (outState τ d hd)) := by
    refine ⟨CAP.voteSpec_functional n, CAP.voteSpec_monotone n, CAP.voteSpec_consistent n, ?_⟩
    intro τ hr d hd
    have he := CAP.voteSpec_exposable n τ hr d hd
    exact ⟨he, eps_step_iff.2 ⟨hd, he, rfl, rfl⟩⟩

/-- Paragraph "Locks in a shared-nothing database": "The coordinator detects
whether the owners' commitments agree and aborts when they do not.  It does not
make the owners agree."  Lean, for the
decision of `CAP/TwoPhaseCommit.lean` (each vote reports whether the owner's
prepare succeeded): the decision is `abort` exactly when some received vote is
no and `commit` exactly when every vote is yes, so once every vote is in it
aborts exactly when the votes do not all say yes.  "Does not make the owners
agree" follows from the monotone decision in `«sec:commitment-conflict/two-phase-commit»`;
that a vote reports the owner's commitments is
`«sec:commitment-conflict/two-phase-commit-prepare»`. -/
theorem «sec:commitment-conflict/two-phase-commit-detects» {n : Nat} (v : CAP.Votes n) :
    (CAP.decide2PC v = .abort ↔ ∃ p, v p = some false) ∧
    (CAP.decide2PC v = .commit ↔ ∀ p, v p = some true) ∧
    ((∀ p, v p ≠ none) → (CAP.decide2PC v = .abort ↔ ¬ ∀ p, v p = some true)) :=
  CAP.decide2PC_detects v

/-- Paragraph "Locks in a shared-nothing database": "Each owner's prepare
reports the commitment it has already made.  The coordinator then makes the
monotone decision whether all owners prepared; it detects whether their
commitments agree and aborts when they do not."

Lean (`CAP.prepareVote`, `CAP.prepare_decide`): owner `p` works from its own
spec and is at state `σ p`; `C p u` says that its output `u` commits the
transaction.  Its prepare votes yes exactly when the commitments it has made
still allow commit (a remaining row at its current input commits).  The
coordinator's decision commits exactly when every owner's commitments allow
commit and aborts exactly when some owner's rule it out.  The decision reads
only the votes, so it changes no owner's state ("It does not make the owners
agree"), and it is monotone and applies no commitment
(`«sec:commitment-conflict/two-phase-commit»`). -/
theorem «sec:commitment-conflict/two-phase-commit-prepare» {n : Nat} {I O : Fin n → Type}
    [∀ p, PO (I p)] [∀ p, PO (O p)] {sp : ∀ p, Spec (I p) (O p)}
    (C : ∀ p, O p → Prop) (σ : ∀ p, State (sp p)) :
    (CAP.decide2PC (CAP.prepareVote C σ) = .commit ↔
      ∀ p, ∃ u, (σ p).R (σ p).cur u ∧ C p u) ∧
    (CAP.decide2PC (CAP.prepareVote C σ) = .abort ↔
      ∃ p, ¬ ∃ u, (σ p).R (σ p).cur u ∧ C p u) :=
  CAP.prepare_decide C σ

/-- Paragraph "Locks in a shared-nothing database": "If the coordinator
instead aborts on timeout before the last vote arrives, that abort applies
another commitment, like closing the polls."  (CIDR version: "A coordinator that aborts on timeout,
before the last vote arrives, issues a commitment, like closing the polls".)

Lean (`CAP/TimeoutAbort.lean`), on the decision `voteSpec` of
`«sec:commitment-conflict/two-phase-commit»`: at `σ_P(v)` with vote `p` missing,
closing the polls (`Figures.closePolls`, a commitment) applies; it is a commitment;
every input `k ⪰ v` with `k p = some b`, for `b` yes or no, had the row
`(k, decide2PC k)` and keeps none; the only rows left are `(v, decide2PC v)`
(with the polls closed, `undecided` is final: abort).  At `yy·` the struck
rows include `(yyy, commit)` and `(yyn, abort)`. -/
theorem «sec:commitment-conflict/2pc-timeout-abort» {m : Nat} (v : CAP.Votes m) (p : Fin m)
    (hp : v p = none) :
    CAP.Timeout.cp.f (canon (CAP.voteSpec m) v) =
        some (Figures.closeState (canon (CAP.voteSpec m) v)) ∧
    (∀ σ τ : State (CAP.voteSpec m), CAP.Timeout.cp.f σ = some τ →
      ∀ k, (∃ u, σ.R k u ∧ ¬ τ.R k u) → ∀ w, ¬ τ.R k w) ∧
    (∀ (b : Bool) (k : CAP.Votes m), v ≼ k → k p = some b →
      (canon (CAP.voteSpec m) v).R k (CAP.decide2PC k) ∧
        ∀ u, ¬ (Figures.closeState (canon (CAP.voteSpec m) v)).R k u) ∧
    (∀ k u, (Figures.closeState (canon (CAP.voteSpec m) v)).R k u ↔
      (k = v ∧ u = CAP.decide2PC v)) :=
  CAP.Timeout.timeout_closes_expansions v p hp

  /-- A timeout before the final vote applies the nonempty poll-closing
  commitment.  The commitment removes rows for canonical runs containing late
  votes. -/
theorem «sec:commitment-conflict/2pc-timeout-abort-local» :
      let c : Commitment (CAP.voteSpec 3) := Dist.ofCAP CAP.Timeout.cp
      ∃ τ, c.app (canon (CAP.voteSpec 3) CAP.Timeout.yyN) = some τ ∧
        ∃ k x ρ, (canon (CAP.voteSpec 3) CAP.Timeout.yyN).R k x ∧ ¬ τ.R k x ∧
          Exec (canon (CAP.voteSpec 3) CAP.Timeout.yyN) [.input k, .output x] ρ ∧ ρ.cur = k := by
    let c : Commitment (CAP.voteSpec 3) := Dist.ofCAP CAP.Timeout.cp
    have happ0 := (CAP.Timeout.timeout_closes_expansions CAP.Timeout.yyN 2 rfl).1
    have happ : c.app (canon (CAP.voteSpec 3) CAP.Timeout.yyN) =
        some (Figures.closeState (canon (CAP.voteSpec 3) CAP.Timeout.yyN)) := happ0
    refine ⟨_, happ, ?_⟩
    exact «prop:commitment-conflict/second-run» (B := fun _ => True) (es := [])
      (σ := canon (CAP.voteSpec 3) CAP.Timeout.yyN) (τ := _) (c := c) (.nil _) happ

end CC.Paper
