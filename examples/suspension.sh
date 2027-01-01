#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
case ${1:?usage: sh examples/suspension.sh output.export} in
  /*) proof=$1 ;;
  *) proof=$PWD/$1 ;;
esac
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
pin=$(cat lean-toolchain)
elan run "$pin" lake build Proof.Audit
lib=$(elan run "$pin" lake env printenv LEAN_PATH)
cp examples/suspension.lean "$work/Suspension.lean"
cp examples/entry.lean "$work/Entry.lean"
cp examples/borrowing.lean "$work/Borrowing.lean"
cp examples/relations.lean "$work/Relations.lean"
cp examples/trampoline.lean "$work/Trampoline.lean"
cd "$work"
export LEAN_PATH="$work:$lib"
for module in Suspension Entry Borrowing Relations Trampoline; do
  elan run "$pin" lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
elan run "$pin" leanexport Suspension Entry Borrowing Relations Trampoline -- \
  Koto.Examples.Entry.prepare Koto.Examples.Entry.conservation \
  Koto.Examples.Borrowing.required_iff Koto.Examples.Borrowing.combined \
  Koto.Examples.Borrowing.replay Koto.Examples.Borrowing.retain_iff Koto.Examples.Borrowing.at_cut \
  Koto.Examples.Borrowing.earlier Koto.Examples.Borrowing.futures Koto.Examples.Borrowing.basis \
  Koto.Examples.Borrowing.search_size Koto.Examples.Borrowing.representative \
  Koto.Examples.Borrowing.computed_basis Koto.Examples.Borrowing.table \
  Koto.Examples.Borrowing.Singleton.sharp Koto.Examples.Borrowing.Singleton.tight \
  Koto.Examples.Borrowing.Singleton.drop_iff Koto.Examples.Borrowing.Singleton.unseen \
  Koto.Examples.Borrowing.Reuse.starts Koto.Examples.Borrowing.Reuse.after_issue \
  Koto.Examples.Borrowing.Example.policy Koto.Examples.Borrowing.projection \
  Koto.Examples.Borrowing.installed Koto.Examples.Borrowing.Example.missing \
  Koto.Examples.Borrowing.Example.minimum Koto.Examples.Borrowing.Example.recording_only \
  Koto.Kernel.recorded Koto.Kernel.schedule_exact Koto.Kernel.open_handoff Koto.Kernel.resume_source \
  Koto.Installed.fits_iff_distinct Koto.Installed.numbered Koto.Installed.sample_iff \
  Koto.Installed.release_iff Koto.Installed.minimal Koto.Kernel.InstalledAt.slots_iff \
  Koto.Kernel.receive_exact Koto.Kernel.InstalledAt.returned Koto.Examples.Cutover.pending \
  Koto.Examples.Named.compile Koto.Examples.Named.source Koto.Examples.Named.terminal \
  Koto.Examples.Relations.adequacy Koto.Examples.Relations.endpoint_merge \
  Koto.Examples.Relations.cannot_branch Koto.Examples.Relations.may_branch \
  Koto.Kernel.View.contextual_iff Koto.Kernel.View.replace \
  Koto.Kernel.View.Keeps.reuse_iff Koto.Kernel.View.Keeps.loss_iff \
  Koto.Examples.Ballot.erases Koto.Examples.Ballot.separate Koto.Examples.Ballot.offers \
  Koto.Examples.Ballot.handoff \
  Koto.Examples.Trampoline.load_reflect Koto.Examples.Trampoline.represents \
  Koto.Examples.Trampoline.completed Koto.Examples.Trampoline.saved \
  Koto.Examples.Trampoline.pending Koto.Examples.Trampoline.commit Koto.Examples.Trampoline.reinstated \
  Koto.Examples.World.valid Koto.Examples.World.erase_iff Koto.Examples.World.observe \
  Koto.Examples.Memory.capacity Koto.Examples.Memory.realizes Koto.Examples.Memory.preservation \
  Koto.Examples.Memory.open_once Koto.Examples.Memory.drain_once Koto.Examples.Memory.returned \
  Koto.Examples.Memory.mounted Koto.Examples.Memory.launch_iff Koto.Examples.Memory.handBack_once \
  Koto.Examples.Memory.continueFrom Koto.Examples.Memory.handoff \
  Koto.Argument.exact_cost Koto.Argument.capacity Koto.Argument.reserve Koto.Argument.grow \
  Koto.Argument.keep Koto.Argument.execute_iff Koto.Argument.soundness Koto.Argument.installed \
  Koto.Kernel.executable_soundness Koto.Kernel.installed_execution Koto.Kernel.end_to_end \
  Koto.Kernel.Run.no_reuse Koto.Kernel.Checked.frame Koto.Kernel.Run.frame \
  Koto.Kernel.Policy.checked Koto.Kernel.policy_more_identity Koto.Kernel.Scheme.application \
  Koto.Examples.Worker.at_cut Koto.Examples.Worker.reject Koto.Examples.Worker.empty_answer \
  Koto.Examples.Worker.resumed Koto.Examples.Worker.shortage Koto.Examples.Worker.observed_move \
  Koto.Kernel.OpenEvaluation.substitution_iff Koto.Kernel.OpenEvaluation.execution \
  Koto.Kernel.OpenEvaluation.specialize Koto.Kernel.OpenEvaluation.erased_calls \
  Koto.Kernel.OpenEvaluation.worker_iff Koto.Kernel.OpenEvaluation.uniform \
  Koto.RecursiveFunctions.CallbackBudget.certified Koto.RecursiveFunctions.CallbackBudget.worker \
  Koto.RecursiveFunctions.CallbackBudget.host_iff Koto.RecursiveFunctions.CallbackBudget.admitted \
  Koto.Examples.Worker.Late.safe Koto.Examples.Worker.Late.returning \
  Koto.Examples.Worker.Late.divergent Koto.Examples.Worker.Late.restricted \
  Koto.Examples.Worker.Late.pending \
  Koto.Examples.Observation.realizes Koto.Examples.Observation.later \
  Koto.Examples.IndexedExit.serve Koto.Examples.Observation.accounting \
  Koto.Examples.Observation.count Koto.Examples.Observation.unique Koto.Examples.Prompt.soundness \
  Koto.Examples.Prompt.capture Koto.Examples.Prompt.abandon Koto.Examples.Prompt.contexts \
  Koto.Examples.Bind.admission Koto.StagedExecution.soundness Koto.StagedExecution.reconstruct \
  Koto.Installed.exact_run Koto.Installed.erase_guards Koto.Installed.execution_frame \
  Koto.RunnerBoundary.Judgment.preservation Koto.RunnerBoundary.Judgment.progress \
  Koto.RunnerBoundary.needs_context Koto.RunnerBoundary.projection_needs_frame > Execution.export
cp Execution.export "$proof"
