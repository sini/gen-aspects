# THE PER-PROCESS RUNNER — relocated from gen-merge's `ci/` (den-hoag-n6dh7 SCC build; ADR-0037,
# den-hoag-3jyxf). Evaluates each cell in `tests-process-cells.nix` in its OWN evaluator process and
# asserts on the EXIT STATUS, the channel a death is on, and the printed value — gen-scope's
# `ci/tests-process.nix` is the precedent gen-merge's own runner cited, and the reasons are
# unchanged: the verdict is a process predicate, not a nix-unit output, and it is evidence only for
# the evaluator that computed it. As `apps.<system>.tests-process` it calls the `nix-instantiate` on
# PATH, and gen-harness's `ci --tests-process` runs it in every column of `evaluators.yml`. Locally:
#   nix develop ./ci --command ci --tests-process
#
# gen-types, gen-memo and gen-scope are read off gen-merge's own `inputs` and gen-graph and
# gen-algebra off gen-schema's — the edges `flake.lock` already records for each — rather than
# declared as inputs of this flake: gen-aspects' graph already carries gen-merge and gen-schema, so
# relocating these two cells here adds no CI-only pin at all (den-hoag-n6dh7).
{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    {
      apps.tests-process.program = pkgs.writeShellScriptBin "tests-process" (
        ''
          set -e
          # The tools the body calls, declared rather than ambient — and never an evaluator.
          export PATH=${
            pkgs.lib.makeBinPath [
              pkgs.coreutils
              pkgs.gnugrep
              pkgs.gnused
              pkgs.jq
            ]
          }:$PATH
          export cells=${./tests-process-cells.nix} libSrc=${../lib}
          # The instance relation's module-question cells, in a file of their own (its header says why).
          export unheldCells=${./tests-process-unheld.nix}
          export plainCells=${./fixtures}/process-plain.nix
          export innerPartCells=${./fixtures}/process-inner-part.nix
          # What a cut key costs a function of many inline values, in a file of their own; the whole directory,
          # since it imports a fixture beside it.
          export cutCells=${./.}/tests-process-cuts.nix
          # What the classes of refused named values cost, likewise.
          export classCells=${./.}/tests-process-classes.nix
          export genPreludeSrc=${inputs.gen-prelude} genIdentitySrc=${inputs.gen-identity}
          export genMergeSrc=${inputs.gen-merge} genSchemaSrc=${inputs.gen-schema}
          export genTypesSrc=${inputs.gen-merge.inputs.gen-types} genMemoSrc=${inputs.gen-merge.inputs.gen-memo}
          export genScopeSrc=${inputs.gen-merge.inputs.gen-scope}
          export genGraphSrc=${inputs.gen-schema.inputs.gen-graph} genAlgebraSrc=${inputs.gen-schema.inputs.gen-algebra}
          # This library's OWN gen-algebra (its guard terms, den-hoag-lwbb1), which gen-schema's pin need
          # not carry: the same input `ci/flake.nix` builds `aspects` with.
          export genAspectsAlgebraSrc=${inputs.gen-algebra}
          # A fresh working directory per run, as gen-scope's runner needs (den-hoag-jutgv).
          TMPDIR=$(mktemp -d) out=$(mktemp)
          export TMPDIR out
          trap 'rm -rf "$TMPDIR" "$out"' EXIT
          cd "$TMPDIR"
          # The evaluator the cells run under, from this process and the binary they call.
          echo "evaluator: $(nix-instantiate --version | sed -n 1p)"
          # A thunk count is defined only for a serial run, so the counted cells below (`thunksAt`, `fireAt`,
          # `checkAt`, `appliedAt`) are serial, and every other cell runs under the column's own evaluator,
          # Determinate's parallel one included. The options are resolved once (gen-harness `lib.serialEval`);
          # `evalArm` carries them only while NIX_SHOW_STATS is set, so a counted cell cannot run unpinned, nor
          # a correctness cell pinned.
          # shellcheck disable=SC1091
          source ${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
          serialEvalOptions "$(command -v nix-instantiate)" || {
            echo "tests-process: CONTROL FAILED: the serial options of $(command -v nix-instantiate) could not be resolved" >&2
            exit 2
          }
          echo "tests-process: serial options: ''${SERIAL_EVAL[*]:-(none)}"
        ''
        + ''
          export NIX_STATE_DIR=$TMPDIR/nix-state NIX_LOG_DIR=$TMPDIR/nix-log
          ran=0
          # The spy's trace label, generated fresh per run and never written down, so no text a cell
          # or a document carries can be mistaken for a firing.
          label="spy-$(head -c 12 /dev/urandom | od -An -tx1 | tr -d ' \n')"
          # traced <arm>: the number of lines on stderr carrying this run's label.
          traced() {
            grep -c "trace: $label\$" "$TMPDIR/err" || true
          }
          die() {
            echo "tests-process: FAILED at cell $1: $2" >&2
            exit 1
          }
          # evalArm <arm> [n]: runs one cell in its own process; leaves rc/val set. The value variable
          # is `val`, never `out` — `out` is the derivation's own output path. `cellsFile` overrides the
          # file evaluated (a wrapper that pins the interning order).
          evalArm() {
            rc=0
            val=$(nix-instantiate ''${NIX_SHOW_STATS:+"''${SERIAL_EVAL[@]}"} --eval --strict --readonly-mode \
              --argstr arm "$1" \
              --argstr libSrc "$libSrc" \
              --argstr genMergeSrc "$genMergeSrc" \
              --argstr genSchemaSrc "$genSchemaSrc" \
              --argstr genPreludeSrc "$genPreludeSrc" \
              --argstr genIdentitySrc "$genIdentitySrc" \
              --argstr genGraphSrc "$genGraphSrc" \
              --argstr genTypesSrc "$genTypesSrc" \
              --argstr genMemoSrc "$genMemoSrc" \
              --argstr genScopeSrc "$genScopeSrc" \
              --argstr genAlgebraSrc "$genAlgebraSrc" \
              --argstr genAspectsAlgebraSrc "$genAspectsAlgebraSrc" \
              --argstr label "$label" \
              --argstr n "''${2:-0}" \
              "''${cellsFile:-$cells}" 2> "$TMPDIR/err") || rc=$?
            ran=$((ran + 1))
          }
          # tracedSuffix <suffix>: the number of lines on stderr carrying "$label-<suffix>".
          tracedSuffix() {
            grep -c "trace: $label-$1\$" "$TMPDIR/err" || true
          }

          # den-hoag-3jyxf: the two same-mechanism constructions ADMITTED AS nta CHILDREN at the
          # 09-25 sitting, relocated verbatim from gen-merge's own runner (den-hoag-n6dh7 SCC build).
          # `evals - doors` is the ruled bridge price (U2-h: one bridge at `schema`); `plain` (a
          # declaration-only evaluation, no `definitions`/`positions`) is 0 exactly when the
          # construction threads as a proper nta child rather than firing a standalone evaluation.
          evalArm nta-extra-modules
          [ "$rc" -eq 0 ] || die nta-extra-modules "expected exit 0, got $rc"
          [ "$val" = '[ "on" "off" ]' ] || die nta-extra-modules "expected [ \"on\" \"off\" ], got '$val'"
          n=$(traced); nd=$(tracedSuffix door); np=$(tracedSuffix plain)
          [ "$n" = "5" ] || die nta-extra-modules "expected 5 evaluations (the ruled bridge price), counted $n"
          [ "$nd" = "4" ] || die nta-extra-modules "expected 4 doors, counted $nd"
          [ "$np" = "0" ] || die nta-extra-modules "expected 0 declaration-only evaluations (an nta child, not a standalone evaluation), counted $np"

          evalArm nta-aspect-module
          [ "$rc" -eq 0 ] || die nta-aspect-module "expected exit 0, got $rc"
          [ "$val" = '[ 10 50 ]' ] || die nta-aspect-module "expected [ 10 50 ], got '$val'"
          n=$(traced); nd=$(tracedSuffix door); np=$(tracedSuffix plain)
          [ "$n" = "2" ] || die nta-aspect-module "expected 2 evaluations (the ruled bridge price), counted $n"
          [ "$nd" = "1" ] || die nta-aspect-module "expected 1 door, counted $nd"
          [ "$np" = "0" ] || die nta-aspect-module "expected 0 declaration-only evaluations (an nta child, not a standalone evaluation), counted $np"

          # den-hoag-7z9yc (b): an aspect whose definitions are functions of the user and say nothing but
          # their class is asked about once, at 2 hosts and at 8: the evaluations with an aspect module, less
          # the same relation's without one, are exactly 1 at both, beside one for each instance, which holds what the
          # modules write as any instance of the aspect does (lib/module-fold.nix): 2 users a host. Asked once per host,
          # the question is 2 and 8.
          # The values are the instances read: 3 per host with the asking one, 2 without.
          questionAt() {
            cellsFile=$unheldCells evalArm "$1" "$2"
            [ "$rc" -eq 0 ] || die "$1" "n=$2: expected exit 0, got $rc"
            [ "$val" = "$3" ] || die "$1" "n=$2: expected $3 instances read, got '$val'"
            evals=$(traced)
            [ "$evals" -gt 0 ] || die "$1" "n=$2: could not measure, the spy counted no evaluation"
          }
          # `-said`: the first definition also says a description, the same at every host, so every host's
          # instances say the same, and those hosts share one evaluation too.
          for arm in unheld-question unheld-question-said; do
            for k in 2 8; do
              questionAt "$arm" "$k" $((3 * k)); q=$evals
              questionAt "$arm-none" "$k" $((2 * k)); c=$evals
              echo "$arm: $((q - c)) evaluations of the aspect modules at $k hosts ($q with them, $c without), $((2 * k)) of them the instances'"
              [ $((q - c - 2 * k)) -eq 1 ] \
                || die "$arm" "the aspect modules are asked $((q - c - 2 * k)) times at $k hosts beside the instances, not once for what the instances say ($q with them, $c without)"
            done
          done
          # `-own`: the description reads the user, so each host's instances say something of their own,
          # and each host is asked once: exactly one evaluation per distinct authored context.
          for k in 2 8; do
            questionAt unheld-question-own "$k" $((3 * k)); q=$evals
            questionAt unheld-question-own-none "$k" $((2 * k)); c=$evals
            echo "unheld-question-own: $((q - c)) evaluations of the aspect modules at $k hosts ($q with them, $c without), $((2 * k)) of them the instances'"
            [ $((q - c - 2 * k)) -eq "$k" ] \
              || die unheld-question-own "the aspect modules are asked $((q - c - 2 * k)) times at $k hosts beside the instances, not once per distinct authored context ($q with them, $c without)"
          done
          # `-inert-own`: the one aspect module defines nothing, so no host is asked and none carries an
          # asking instance (2 read per host, as with no module; 3 is an asking instance minted anyway).
          for k in 2 8; do
            questionAt unheld-question-inert-own "$k" $((2 * k)); q=$evals
            questionAt unheld-question-own-none "$k" $((2 * k)); c=$evals
            echo "unheld-question-inert-own: $((q - c)) evaluations of the aspect modules at $k hosts ($q with it, $c without)"
            [ $((q - c)) -eq 0 ] \
              || die unheld-question-inert-own "a module that defines nothing is asked $((q - c)) times at $k hosts, not 0 ($q with it, $c without)"
          done

          # den-hoag-ftmcn: a definition's guard is checked once, where its fragment is built, and the mint
          # reads that checked record. `mint-width` mints one aspect of two definitions once per user, two
          # users a host, at 2 and 8 hosts, with each definition saying 1 or 33 fields. Checking a guard
          # costs per field, so what the 32 more fields add to the cost of 6 more hosts is the mints' share
          # of checking (and of reading the fired fields, which no mint avoids). Measured on Nix 2.36.0 it is
          # 62 thunks per field per host; a mint that checks each definition again reads 598, and one such
          # check of one definition per host adds 134. The ceiling, 128, reds at that one check. The other
          # counters are printed beside it.
          mintAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            cellsFile=$unheldCells evalArm mint-width "$1:$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die mint-width "$1 hosts, $2 fields: expected exit 0, got $rc"
            [ "$val" = $((2 * $1)) ] || die mint-width "$1 hosts, $2 fields: expected $((2 * $1)) instances read, got '$val'"
            [ -s "$TMPDIR/stats" ] || die mint-width "$1 hosts, $2 fields: could not measure, no statistics written"
            for ctr in nrThunks nrFunctionCalls nrPrimOpCalls totalBytes; do
              v=$(sed -n "s/.*\"$ctr\": *\([0-9][0-9]*\).*/\1/p" "$TMPDIR/stats")
              [ -n "$v" ] || die mint-width "$1 hosts, $2 fields: could not measure, no $ctr in the statistics"
              eval "mw_''${ctr}_$1_$2=$v"
            done
          }
          mintAt 2 1
          mintAt 8 1
          mintAt 2 33
          mintAt 8 33
          for ctr in nrThunks nrFunctionCalls nrPrimOpCalls totalBytes; do
            eval "h1=\$((mw_''${ctr}_8_1 - mw_''${ctr}_2_1)) h33=\$((mw_''${ctr}_8_33 - mw_''${ctr}_2_33))"
            echo "mint-width: $ctr $h1 / $h33 over 6 hosts at 1 / 33 fields, $((h33 - h1)) for the 32 more"
          done
          mwg=$(((mw_nrThunks_8_33 - mw_nrThunks_2_33) - (mw_nrThunks_8_1 - mw_nrThunks_2_1)))
          [ "$mwg" -gt 0 ] || die mint-width "could not measure: the 32 more fields cost the 6 more hosts nothing ($mwg thunks)"
          [ "$mwg" -le $((6 * 32 * 128)) ] \
            || die mint-width "the mints check a definition again: the 32 more fields cost the 6 more hosts $mwg thunks, over 128 per field per host"
          # den-hoag-ftmcn: the half `mint-width` cannot see. `mint-defs` is the same fleet at 2 hosts with 1 or 4
          # such aspects: the relation's definition table (`defsOf`) is built once per aspect, so its share of
          # what 32 more fields cost 3 more aspects is per aspect, not per host. Measured on Nix 2.36.0 it is
          # 154 thunks per field per aspect; a table that checks each definition again reads 658. The ceiling,
          # 256, reds at one such check of one definition per aspect (154 + 252).
          defsAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            cellsFile=$unheldCells evalArm mint-defs "$1:$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die mint-defs "$1 aspects, $2 fields: expected exit 0, got $rc"
            [ "$val" = $((4 * $1)) ] || die mint-defs "$1 aspects, $2 fields: expected $((4 * $1)) instances read, got '$val'"
            [ -s "$TMPDIR/stats" ] || die mint-defs "$1 aspects, $2 fields: could not measure, no statistics written"
            for ctr in nrThunks nrFunctionCalls nrPrimOpCalls totalBytes; do
              v=$(sed -n "s/.*\"$ctr\": *\([0-9][0-9]*\).*/\1/p" "$TMPDIR/stats")
              [ -n "$v" ] || die mint-defs "$1 aspects, $2 fields: could not measure, no $ctr in the statistics"
              eval "md_''${ctr}_$1_$2=$v"
            done
          }
          defsAt 1 1
          defsAt 4 1
          defsAt 1 33
          defsAt 4 33
          for ctr in nrThunks nrFunctionCalls nrPrimOpCalls totalBytes; do
            eval "a1=\$((md_''${ctr}_4_1 - md_''${ctr}_1_1)) a33=\$((md_''${ctr}_4_33 - md_''${ctr}_1_33))"
            echo "mint-defs: $ctr $a1 / $a33 over 3 aspects at 1 / 33 fields, $((a33 - a1)) for the 32 more"
          done
          mdg=$(((md_nrThunks_4_33 - md_nrThunks_1_33) - (md_nrThunks_4_1 - md_nrThunks_1_1)))
          [ "$mdg" -gt 0 ] || die mint-defs "could not measure: the 32 more fields cost the 3 more aspects nothing ($mdg thunks)"
          [ "$mdg" -le $((3 * 32 * 256)) ] \
            || die mint-defs "the definition table checks a definition again: the 32 more fields cost the 3 more aspects $mdg thunks, over 256 per field per aspect"

          # den-hoag-daqr6: the question whether an instance cuts is asked once for the instance and reads its
          # content once, so one more value in what a function returns costs the same at every width, in thunks
          # and in attributed bytes. Every shape at five widths, with the cut key absent, declared and unused,
          # and in force: the cost of one value from 64 to 128 is bounded by 1.02x its cost from 8 to 16.
          # Function calls are bounded with them: a comparison of every value with every other shows there first.
          # `unserved` is bounded in thunks alone: without a cut key too, choosing among the parts nothing
          # supplies compares each with every other (lib/instance.nix `fewest`), in calls and their bytes.
          countedAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm "$1" "$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die "$1" "n=$2: expected exit 0, got $rc"
            [ -s "$TMPDIR/stats" ] || die "$1" "n=$2: could not measure, no statistics written"
            thunks=$(jq .nrThunks "$TMPDIR/stats")
            bytes=$(jq '.envs.bytes + .list.bytes + .sets.bytes + .values.bytes + .symbols.bytes' "$TMPDIR/stats")
            calls=$(jq .nrFunctionCalls "$TMPDIR/stats")
            primops=$(jq .nrPrimOpCalls "$TMPDIR/stats")
          }
          cutAt() {
            cellsFile=$cutCells countedAt "$1" "$2"
            [ "$val" -gt 0 ] || die "$1" "n=$2: could not measure, the relation publishes no edge"
          }
          cutOver=""
          for shape in flat anonymous inside paired cutting static parts unserved; do
            for mode in keyless unused used; do
              # no key is declared to read an aspect's `without`, and these values write it
              [ "$shape-$mode" != cutting-keyless ] || continue
              arm="$shape-$mode" ts="" bs="" cs=""
              for k in 8 16 32 64 128; do
                cutAt "$arm" "$k"
                ts="$ts $thunks" bs="$bs $bytes" cs="$cs $calls"
              done
              echo "$arm: thunks$ts, bytes$bs, calls$cs at 8 16 32 64 128 values"
              bounded=("$ts" "$bs" "$cs")
              [ "$shape" != unserved ] || bounded=("$ts")
              for series in "''${bounded[@]}"; do
                read -r c8 c16 _ c64 c128 <<<"$series"
                first=$((c16 - c8)) last=$((c128 - c64))
                [ "$first" -gt 0 ] || die "$arm" "could not measure, 8 more values cost $first"
                # `first` is over 8 values and `last` over 64
                [ $((100 * last)) -le $((102 * 8 * first)) ] || cutOver="$cutOver $arm"
              done
            done
          done
          [ -z "$cutOver" ] || die cut-question "one more value costs more the more there are:$cutOver"
          # The same question over the sets a holder is kept with: its places are read once, not once per set, so
          # one part more costs a small share of the walk without it. At `n` values under `n` sets the two arms
          # are compared, in thunks, attributed bytes and function calls: a walk per set reads 2.7x in thunks at 128.
          for k in 64 128; do
            cutAt setsbare-used "$k"
            bt=$thunks bb=$bytes bc=$calls
            cutAt sets-used "$k"
            echo "cut-sets: thunks $thunks with a part and $bt without, bytes $bytes and $bb, calls $calls and $bc, at $k values under $k sets"
            [ $((100 * thunks)) -le $((125 * bt)) ] && [ $((100 * bytes)) -le $((125 * bb)) ] && [ $((100 * calls)) -le $((125 * bc)) ] \
              || die cut-sets "a part costs a walk of its holder's values for each set: n=$k, thunks $thunks against $bt, bytes $bytes against $bb, calls $calls against $bc"
          done

          # den-hoag-sjfxa: what a scope cuts at places costs what the same cuts written in the tree cost, since an
          # element's places are joined once for the scope and read by every visit. `place` is held within 5% of
          # `written`, in thunks, attributed bytes, function calls and primop calls; a join for each visit reads 1.11x in
          # thunks and 1.14x in bytes in `visits`. Where one place has `n` functions or hosts beside it (`passes`,
          # `hosts`) the scope walks them all by visits, so it is held to the same tree with a cut written above them
          # all (`used`). `place` is bounded along its own axis too, as above, but for `depth`, whose places are
          # strings of `n` levels, and `passes`: a walk by visits copies its state in every pass, whoever cuts.
          placeOver=""
          declare -A grown=()
          for shape in visits values owned again depth many passes hosts; do
            twin=written
            case "$shape" in passes | hosts) twin=used ;; esac
            ts="" bs="" cs="" ps=""
            for k in 8 16 64 128; do
              cutAt "$shape-place" "$k"
              ts="$ts $thunks" bs="$bs $bytes" cs="$cs $calls" ps="$ps $primops"
              [ "$k" -ge 64 ] || continue
              pv=$val placed=("$thunks" "$bytes" "$calls" "$primops")
              cutAt "$shape-$twin" "$k"
              written=("$thunks" "$bytes" "$calls" "$primops")
              echo "cut-places $shape: ''${placed[*]} by the scope and ''${written[*]} $twin (thunks bytes calls primops) at $k"
              [ "$pv" = "$val" ] || die cut-places "$shape, n=$k: the scope's cuts publish $pv edges and stopped targets, the written ones $val"
              for i in 0 1 2 3; do
                [ $((100 * placed[i])) -le $((105 * written[i])) ] || placeOver="$placeOver $shape:$k"
              done
            done
            [ "$shape" != depth ] && [ "$shape" != passes ] || continue
            for series in "$ts" "$bs" "$cs" "$ps"; do
              read -r c8 c16 c64 c128 <<<"$series"
              first=$((c16 - c8)) last=$((c128 - c64))
              [ "$first" -gt 0 ] || die "$shape-place" "could not measure, 8 more places cost $first"
              [ $((100 * last)) -le $((103 * 8 * first)) ] || placeOver="$placeOver $shape:slope"
              grown[$shape]="''${grown[$shape]:-} $last"
            done
          done
          [ -z "$placeOver" ] || die cut-places "a scope's cuts at places cost more than the same cuts written in the tree, or more the more there are:$placeOver"
          # A function reached 16 times, each a pass later, is still read once for the scope: one value more in it
          # costs at most 1.4x what it costs reached once. Its places joined again in each pass read 1.8x.
          read -ra once <<<"''${grown[values]}"
          read -ra more <<<"''${grown[again]}"
          echo "cut-places: 64 more values cost ''${more[*]} reached 16 times and ''${once[*]} reached once"
          for i in 0 1 2 3; do
            [ $((100 * more[i])) -le $((140 * once[i])) ] \
              || die cut-places "a function's places are joined again in each pass that reaches it: 64 more values cost ''${more[*]} against ''${once[*]}"
          done
          # Two scopes of one host, one of which cuts below a function that both reach: the function is applied once.
          cutAt twice-place 1
          n=$(traced)
          [ "$n" = 1 ] || die cut-places "a function that two scopes share is applied $n times, not once, where one of them cuts below it"

          # den-hoag-s3xjx: the components of an instance's refused values are built once for each name position
          # and §2 key, and each sighting's id is read off them. Identical values and values under names of
          # their own cost the same at every width: from 64 to 128 one value costs at most 1.25x what it costs from
          # 8 to 16 (the component is a list grown value by value, and the three evaluators count its first steps
          # differently; built once per sighting it is over 5x). `n` DIFFERENT values under one name are
          # compared pair by pair, which is what tells them apart, so there the cost of one value from 64 to
          # 128 is bounded by 3x its cost from 8 to 16; asked once per sighting it is over 20x.
          classOver=""
          for arm in same twice differ; do
            ts="" bs=""
            for k in 8 16 32 64 128; do
              cellsFile=$classCells countedAt "$arm" "$k"
              want=$k
              [ "$arm" != same ] || want=1
              [ "$val" = "$want" ] || die "classes-$arm" "n=$k: expected $want classes, got '$val'"
              ts="$ts $thunks" bs="$bs $bytes"
            done
            echo "classes-$arm: thunks$ts, bytes$bs at 8 16 32 64 128 values"
            bound=125
            [ "$arm" != differ ] || bound=300
            for series in "$ts" "$bs"; do
              read -r c8 c16 _ c64 c128 <<<"$series"
              first=$((c16 - c8)) last=$((c128 - c64))
              [ "$first" -gt 0 ] || die "classes-$arm" "could not measure, 8 more values cost $first"
              [ $((100 * last)) -le $((bound * 8 * first)) ] || classOver="$classOver $arm"
            done
          done
          [ -z "$classOver" ] || die refused-classes "one more value costs more the more there are:$classOver"
          # An aspect nobody lists, writing a value of a refused value's name, costs that value's reader what it
          # costs a reader of unnamed values: from 64 to 128 such aspects, at most 1.1x. A join asked before the
          # mint's answer reads every one of their includes, over 2x.
          beside() {
            cellsFile=$classCells countedAt "$1" "$2"
            [ "$val" = "$3" ] || die "$1" "n=$2: expected $3 classes, got '$val'"
          }
          beside beside-refused 64 1; r1=$thunks; beside beside-refused 128 1; r2=$thunks
          beside beside-unnamed 64 2; u1=$thunks; beside beside-unnamed 128 2; u2=$thunks
          echo "classes-beside: 64 more unlisted aspects cost $((r2 - r1)) thunks beside a refused value, $((u2 - u1)) beside unnamed ones"
          [ $((u2 - u1)) -gt 0 ] || die classes-beside "could not measure: the control does not grow ($u1 / $u2)"
          [ $((100 * (r2 - r1))) -le $((110 * (u2 - u1))) ] \
            || die classes-beside "a refused value reads the aspects nobody lists: $((r2 - r1)) thunks against $((u2 - u1))"

          # den-hoag-gkar9: aspectsRoot's per-key collection is linear. thunksAt <n> runs the cell at
          # size n with the evaluator's statistics on and leaves `thunks` set; statistics that were
          # not written die as COULD NOT MEASURE, never read as a count.
          thunksAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm aspects-root-linear "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die aspects-root-linear "n=$1: expected exit 0, got $rc"
            [ "$val" = "$1" ] || die aspects-root-linear "n=$1: expected $1, got '$val'"
            [ -s "$TMPDIR/stats" ] || die aspects-root-linear "n=$1: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die aspects-root-linear "n=$1: could not measure, no nrThunks in the statistics"
          }
          thunksAt 100; t1=$thunks
          thunksAt 200; t2=$thunks
          thunksAt 400; t3=$thunks
          echo "aspects-root-linear: thunks $t1 / $t2 / $t3 at n = 100 / 200 / 400"
          # Linear, the second slope is exactly twice the first (measured on all three evaluators); a
          # per-key scan of every definition adds 4n² and roughly quadruples it. 0.5% slack.
          [ $((100 * (t3 - t2))) -le $((201 * (t2 - t1))) ] \
            || die aspects-root-linear "thunks grow faster than linear in n: $t1 / $t2 / $t3 at n = 100 / 200 / 400"

          # den-hoag-gkar9 term 2: delivering a fired plain-data guard body costs the same at every width.
          # fireAt <arm> <n> leaves `thunks` set, read as above.
          fireAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm "$1" "$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die guard-fire-width "$1 n=$2: expected exit 0, got $rc"
            [ "$val" = "$2" ] || die guard-fire-width "$1 n=$2: expected $2, got '$val'"
            [ -s "$TMPDIR/stats" ] || die guard-fire-width "$1 n=$2: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die guard-fire-width "$1 n=$2: could not measure, no nrThunks in the statistics"
          }
          fireAt guard-fire-true 16; a1=$thunks
          fireAt guard-fire-false 16; b1=$thunks
          fireAt guard-fire-true 64; a2=$thunks
          fireAt guard-fire-false 64; b2=$thunks
          d1=$((a1 - b1)); d2=$((a2 - b2))
          echo "guard-fire-width: delivery $d1 / $d2 thunks over 32 firings at width 16 / 64"
          # Served as written, the delivery is the same at both widths; resolving the body back from its
          # term costs per field per firing. 1% slack.
          [ "$d1" -gt 0 ] || die guard-fire-width "could not measure: no delivery at width 16 ($a1 - $b1)"
          [ $((100 * d2)) -le $((101 * d1)) ] \
            || die guard-fire-width "delivery grows with body width: $d1 / $d2 thunks over 32 firings at width 16 / 64"

          # den-hoag-egkyp: a guard's declaration check costs its floor per body field. checkAt <arm> <n>
          # leaves `thunks` set, read as above.
          checkAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm "$1" "$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die guard-check-width "$1 n=$2: expected exit 0, got $rc"
            [ "$val" = "$2" ] || die guard-check-width "$1 n=$2: expected $2, got '$val'"
            [ -s "$TMPDIR/stats" ] || die guard-check-width "$1 n=$2: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die guard-check-width "$1 n=$2: could not measure, no nrThunks in the statistics"
          }
          checkAt guard-check-check 16; k1=$thunks
          checkAt guard-check-data 16; e1=$thunks
          checkAt guard-check-check 64; k2=$thunks
          checkAt guard-check-data 64; e2=$thunks
          s=$(((k2 - e2) - (k1 - e1)))
          echo "guard-check-width: the declaration check costs $s thunks over the 48 fields from width 16 to 64"
          # The lift visits each field once and the clause reads only what can refuse: 2 thunks per
          # field, the child's place in its parent and its (lazy) term, measured identical on all three
          # evaluators. Checking the clause over the lifted body costs 244.
          [ "$s" -gt 0 ] || die guard-check-width "could not measure: the check costs nothing over width ($k1 - $e1, $k2 - $e2)"
          [ "$s" -le $((48 * 2)) ] \
            || die guard-check-width "the declaration check costs more than 2 thunks per body field: $s over 48 fields"

          # den-hoag-1cw8z: the refusal renderer stays on the error path. n aspects, each a lone guard and a
          # carrier, placed, checked and fired where the condition holds, at n = 1 / 8 / 32. Each counter's
          # rise over 7 aspects, then over 24 (thunks, function calls, primop calls), is pinned EXACTLY per
          # evaluator family, as gen-merge's redeclaration-cost pins are: any growth reds, and so does a fall,
          # which re-anchors the pin. The original comparison covered the renderer change to read `message`
          # only where it is a string. Forcing a carrier's refusal position on the success path reads one more
          # thunk and two more primop calls per aspect, and reds. Allocated bytes are printed and not pinned: the
          # same sources read different totals outside this runner (Determinate by 20480 over 24 aspects).
          successFamily=$(nix-instantiate --version | sed -n 1p | sed -nE 's/^nix-instantiate \((Determinate|Lix|Nix)[ ,)].*/\1/p')
          [ -n "$successFamily" ] || die guard-success-path "could not measure: no evaluator family of Nix, Determinate and Lix in '$(nix-instantiate --version | sed -n 1p)'"
          # One thunk less for each aspect than 13986 and 47952: `kindOf` (lib/types.nix) told the kind of a key through a
          # binding of its own, which said nothing. It answers the same. Who asks it: the law of several definitions
          # (lib/content-law.nix), where guards fire and where the plain definitions beside one are judged; the body of
          # a lone guard (`oneAt`); and the fold with the aspect's modules (`kindAt`, lib/module-account.nix). A path
          # below the aspect costs `oneAt` one thunk for each nested key, which this pays.
          # Seven thunks and five calls less for each aspect than 13979 and 47928: a body with declared keys alone is not asked for
          # undeclared ones (`undeclaredRefusal`).
          # The three families read the same figures at this lock; a family that parts re-anchors its own arm.
          case "$successFamily" in
            Determinate | Lix | Nix) successPins="nrThunks:13930:47760 nrFunctionCalls:10577:36264 nrPrimOpCalls:12110:41520" ;;
          esac
          successAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm guard-success-path "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die guard-success-path "n=$1: expected exit 0, got $rc"
            [ "$val" = "$1" ] || die guard-success-path "n=$1: expected $1, got '$val'"
            [ -s "$TMPDIR/stats" ] || die guard-success-path "n=$1: could not measure, no statistics written"
            for ctr in nrThunks nrFunctionCalls nrPrimOpCalls totalBytes; do
              v=$(sed -n "s/.*\"$ctr\": *\([0-9][0-9]*\).*/\1/p" "$TMPDIR/stats")
              [ -n "$v" ] || die guard-success-path "n=$1: could not measure, no $ctr in the statistics"
              eval "gs_''${ctr}_$1=$v"
            done
          }
          successAt 1
          successAt 8
          successAt 32
          echo "guard-success-path: $successFamily totalBytes $((gs_totalBytes_8 - gs_totalBytes_1)) over 7 aspects, $((gs_totalBytes_32 - gs_totalBytes_8)) over 24 (not pinned)"
          for pin in $successPins; do
            ctr=''${pin%%:*} rest=''${pin#*:}
            p1=''${rest%:*} p2=''${rest#*:}
            eval "d1=\$((gs_''${ctr}_8 - gs_''${ctr}_1)) d2=\$((gs_''${ctr}_32 - gs_''${ctr}_8))"
            [ "$d1" -gt 0 ] && [ "$d2" -gt 0 ] || die guard-success-path "could not measure: an aspect costs no $ctr ($d1, $d2)"
            echo "guard-success-path: $successFamily $ctr $d1 over 7 aspects, $d2 over 24 (pins $p1, $p2)"
            [ "$d1" = "$p1" ] && [ "$d2" = "$p2" ] \
              || die guard-success-path "$successFamily: an aspect's success-path $ctr moved: $d1 over 7 aspects and $d2 over 24, pinned at $p1 and $p2"
          done

          # den-hoag-016hl / den-hoag-cg8kg: a guard chain is one guard, so checking, keying and firing
          # n chains costs per guard what n flat guards cost. chainAt <arm> <n> leaves `thunks` set, read
          # as above. Per-guard slopes at n = 100 / 200 / 400 / 800, for a guard with no chain (`-plain`),
          # a chain (`-nest`) and its flat form (`-flat`).
          chainAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm "$1" "$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die guard-chain-cost "$1 n=$2: expected exit 0, got $rc"
            [ "$val" = "$2" ] || die guard-chain-cost "$1 n=$2: expected $2, got '$val'"
            [ -s "$TMPDIR/stats" ] || die guard-chain-cost "$1 n=$2: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die guard-chain-cost "$1 n=$2: could not measure, no nrThunks in the statistics"
          }
          # chainSlopes <arm>: leaves s1 s2 s3, the per-guard slopes (thunks x 100 per guard) over the three
          # steps, and dies unless each step is within 5% of the first (linear in n).
          chainSlopes() {
            chainAt "$1" 100; c1=$thunks
            chainAt "$1" 200; c2=$thunks
            chainAt "$1" 400; c3=$thunks
            chainAt "$1" 800; c4=$thunks
            s1=$(((c2 - c1) * 100 / 100)); s2=$(((c3 - c2) * 100 / 200)); s3=$(((c4 - c3) * 100 / 400))
            echo "$1: per-guard thunks x100 $s1 / $s2 / $s3 over n = 100 / 200 / 400 / 800"
            [ "$s1" -gt 0 ] || die guard-chain-cost "$1: could not measure, the per-guard slope is $s1"
            for s in "$s2" "$s3"; do
              [ $((100 * s)) -ge $((95 * s1)) ] && [ $((100 * s)) -le $((105 * s1)) ] \
                || die guard-chain-cost "$1: per-guard cost is not linear in n: $s1 / $s2 / $s3 (x100) over n = 100 / 200 / 400 / 800"
            done
          }
          chainSlopes guard-chain-plain
          chainSlopes guard-chain-flat; f3=$s3
          chainSlopes guard-chain-nest; n3=$s3
          # A chain is checked into one flat `all`: per guard it costs its flat form plus the walk over its
          # one link (1.009x, 1,824 against 1,808 thunks per guard, on Nix 2.36.0). 5% bound.
          [ $((100 * n3)) -le $((105 * f3)) ] \
            || die guard-chain-cost "a chain costs more than 1.05x its flat form per guard: $n3 against $f3 (thunks x100)"

          # An aspect type redeclared: what each declaration after the first costs, in thunks, function calls and primop
          # calls, over 2 more and then 6 more. Bounded at the measured figures: the relation is stated once from its
          # inputs, and the cnf's key lists are bound once and not filtered per construction.
          redeclareAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            cellsFile=$unheldCells evalArm cnf-redeclare "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die cnf-redeclare "n=$1: expected exit 0, got $rc"
            [ "$val" = "$1" ] || die cnf-redeclare "n=$1: expected $1, got '$val'"
            [ -s "$TMPDIR/stats" ] || die cnf-redeclare "n=$1: could not measure, no statistics written"
            for ctr in nrThunks nrFunctionCalls nrPrimOpCalls; do
              v=$(sed -n "s/.*\"$ctr\": *\([0-9][0-9]*\).*/\1/p" "$TMPDIR/stats")
              [ -n "$v" ] || die cnf-redeclare "n=$1: could not measure, no $ctr in the statistics"
              eval "cr_''${ctr}_$1=$v"
            done
          }
          redeclareAt 1
          redeclareAt 3
          redeclareAt 9
          # Lix counts the first step lower than Nix and Determinate do, and the second alike.
          redeclareFamily=$(nix-instantiate --version | sed -n 1p | sed -nE 's/^nix-instantiate \((Determinate|Lix|Nix)[ ,)].*/\1/p')
          [ -n "$redeclareFamily" ] || die cnf-redeclare "could not measure: no evaluator family of Nix, Determinate and Lix in '$(nix-instantiate --version | sed -n 1p)'"
          case "$redeclareFamily" in
            Lix) redeclareBounds="nrThunks:3937:8118 nrFunctionCalls:2157:4458 nrPrimOpCalls:3014:5922" ;;
            Determinate | Nix) redeclareBounds="nrThunks:3966:8118 nrFunctionCalls:2164:4458 nrPrimOpCalls:3026:5922" ;;
          esac
          for bound in $redeclareBounds; do
            ctr=''${bound%%:*} rest=''${bound#*:}
            m1=''${rest%:*} m2=''${rest#*:}
            eval "d1=\$((cr_''${ctr}_3 - cr_''${ctr}_1)) d2=\$((cr_''${ctr}_9 - cr_''${ctr}_3))"
            [ "$d1" -gt 0 ] && [ "$d2" -gt 0 ] || die cnf-redeclare "could not measure: a redeclaration costs no $ctr ($d1, $d2)"
            echo "cnf-redeclare: $ctr $d1 over 2 more declarations, $d2 over 6 (bounds $m1, $m2)"
            [ "$d1" -le "$m1" ] && [ "$d2" -le "$m2" ] \
              || die cnf-redeclare "redeclaring an aspect type costs more $ctr than its bound: $d1 over 2 more declarations and $d2 over 6, bounded at $m1 and $m2"
          done

          # den-hoag-named-include-instance-bodies-sfkyy: an applied named value's class costs a constant
          # per sighting. appliedAt <arm> <n> leaves `thunks` set, read as above.
          appliedAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm "$1" "$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die "$1" "n=$2: expected exit 0, got $rc"
            [ -n "$val" ] && [ "$val" -gt 0 ] || die "$1" "n=$2: expected a site count, got '$val'"
            [ -s "$TMPDIR/stats" ] || die "$1" "n=$2: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die "$1" "n=$2: could not measure, no nrThunks in the statistics"
          }
          # A reader on a single chain must see the deepest binding. Count a
          # difference so loading the library cannot hide per-reader growth.
          # Reading innermost checks coordinates without opening the member lists.
          appliedAt node-door-chain 1
          [ "$val" = 1 ] || die node-door-chain "expected the one child, got $val"
          door1=$thunks
          appliedAt node-door-chain 65
          [ "$val" = 65 ] || die node-door-chain "expected 65 children, got $val"
          echo "node-door-chain: $((thunks - door1)) thunks over 64 additional readers"
          [ $((thunks - door1)) -eq $((85 * 64)) ] || die node-door-chain "expected 85 thunks per additional reader"
          appliedAt applied-factory 100; f1=$thunks
          appliedAt applied-factory 200; f2=$thunks
          appliedAt applied-factory 400; f3=$thunks
          echo "applied-factory: thunks $f1 / $f2 / $f3 at n = 100 / 200 / 400"
          # n distinct contents at one key are n digests, so the second slope is twice the first (2.000 on
          # Nix and Determinate, 2.001 on Lix); deciding them pairwise makes it 2.5 or more. 5% slack, for
          # the slowly growing term Lix reads on every applied fixture, its unnamed control included.
          [ $((100 * (f3 - f2))) -le $((210 * (f2 - f1))) ] \
            || die applied-factory "thunks grow faster than linear in n: $f1 / $f2 / $f3 at n = 100 / 200 / 400"
          # Compare fleets that differ at every vertex so a named-content walk cannot cancel.
          # Unnamed content costs five extra thunks per host. Pin that slope in both directions
          # by removing it before comparing the residuals. Common work still cancels.
          onehostAt() {
            appliedAt applied-onehost "$1"; a=$thunks
            appliedAt applied-onehost-unnamed "$1"; b=$thunks
            o=$((a - b + 5 * $1))
            echo "applied-onehost: n=$1 named=$a unnamed=$b adjusted=$o"
            [ "$b" -gt 0 ] && [ "$o" -gt 0 ] \
              || die applied-onehost "n=$1: expected a positive control and adjusted cost"
          }
          onehostAt 16; o1=$o; h1=$a
          onehostAt 128; o2=$o; h2=$a
          [ $((100 * o2)) -le $((101 * o1)) ] && [ $((100 * o1)) -le $((101 * o2)) ] \
            || die applied-onehost "adjusted costs differ by more than 1%: $o1 / $o2 at 16 / 128 hosts"
          # What walking every OTHER vertex's site structure costs per extra host (a consumer projecting every
          # instance walks them all): the lift arm less the one-host read, between 16 and 128 hosts. A
          # bound, not a ratio: the walk is 36 thunks per vertex on all three evaluators against the bound
          # of 37 (main reads 41 in this harness through its two-argument `iid entry` call), so one more
          # thunk per site reads exactly the bound and passes, and two more red it, which the
          # named-less-unnamed figure above cannot see (both arms share the walk).
          appliedAt applied-onehost-lift 16; l1=$thunks
          appliedAt applied-onehost-lift 128; l2=$thunks
          wk=$(((l2 - h2) - (l1 - h1)))
          echo "applied-onehost-lift: the structural walk costs $wk thunks over 112 extra hosts"
          [ "$wk" -gt 0 ] || die applied-onehost-lift "could not measure: the walk costs nothing ($l1 - $h1, $l2 - $h2)"
          [ "$wk" -le $((112 * 37)) ] \
            || die applied-onehost-lift "the structural walk costs more than 37 thunks per extra host: $wk over 112"
          # The same over STAMPED typed content (its `meta.sighting` set by another evaluation): whether a site
          # names its node is decided structurally on the applied stratum, so the walk builds no vertex's
          # index. 49 thunks per extra host on all three evaluators; deciding it from the index reads 163.
          appliedAt applied-onehost-stamped 16; s1=$thunks
          appliedAt applied-onehost-stamped-lift 16; t1=$thunks
          appliedAt applied-onehost-stamped 128; s2=$thunks
          appliedAt applied-onehost-stamped-lift 128; t2=$thunks
          ws=$(((t2 - s2) - (t1 - s1)))
          echo "applied-onehost-stamped-lift: the structural walk over stamped content costs $ws thunks over 112 extra hosts"
          [ "$ws" -gt 0 ] || die applied-onehost-stamped-lift "could not measure: the walk costs nothing ($t1 - $s1, $t2 - $s2)"
          [ "$ws" -le $((112 * 49)) ] \
            || die applied-onehost-stamped-lift "the structural walk over stamped content costs more than 49 thunks per extra host: $ws over 112"
          # What a value's width costs the classes, at 16 and 32 hosts: the named arms less the unnamed
          # control, between widths 16 and 64. A value shared by every host is read once, so the cost is
          # the same at both host counts; read per host, it doubles.
          widthAt() {
            appliedAt applied-mixed-w64 "$1"; a=$thunks
            appliedAt applied-mixed-w16 "$1"; b=$thunks
            appliedAt applied-unnamed-w64 "$1"; c=$thunks
            appliedAt applied-unnamed-w16 "$1"; d=$thunks
            [ $((c - d)) -gt 0 ] || die applied-mixed "n=$1: could not measure: the unnamed control reads no width ($c - $d)"
            w=$(((a - b) - (c - d)))
          }
          widthAt 16; w1=$w
          widthAt 32; w2=$w
          echo "applied-mixed: the width costs the classes $w1 / $w2 thunks at 16 / 32 hosts"
          [ $((100 * w2)) -le $((100 * w1 + 50)) ] \
            || die applied-mixed "a value's width costs the classes per host: $w1 / $w2 thunks at 16 / 32 hosts"
          # n static classes at the applied key. MINTED (`sfactory`): what the applied stratum adds (the arm
          # less `-static`, the same relation's static costs read alone, in its own process) is linear in n,
          # its index and its join both. Main's static classing (quadratic in classes at one key) is paid
          # in both arms. A scan of every static class at the key, per sighting or once per key, is
          # quadratic.
          for k in 100 200 400; do
            appliedAt applied-sfactory "$k"; a=$thunks
            appliedAt applied-sfactory-static "$k"; b=$thunks
            eval "j$k=$((a - b))"
          done
          echo "applied-sfactory: the applied stratum costs $j100 / $j200 / $j400 thunks over the static at n = 100 / 200 / 400"
          [ $((j200 - j100)) -gt 0 ] || die applied-sfactory "could not measure: the increment does not grow ($j100 / $j200)"
          [ $((100 * (j400 - j200))) -le $((210 * (j200 - j100))) ] \
            || die applied-sfactory "the applied stratum over n static classes grows faster than linear: $j100 / $j200 / $j400 at n = 100 / 200 / 400"
          # REFUSED (`sfnfactory`): a sighting the mint refuses joins no static class and builds none
          # (den-hoag-s3xjx), so the applied arm does not pay the static classing at all: it is linear in n on
          # its own, and costs less than the static read alone. A join that asks the static classes first pays
          # them and reds both.
          # The bound is 2.01, not the 2.1 used elsewhere: the steps are exactly 2.0, and half a thunk per pair
          # of applied sightings already passes 2.01.
          for k in 100 200 400; do
            appliedAt applied-sfnfactory "$k"; eval "a$k=$thunks"
            appliedAt applied-sfnfactory-static "$k"; eval "b$k=$thunks"
          done
          echo "applied-sfnfactory: thunks $a100 / $a200 / $a400, the static read alone $b100 / $b200 / $b400, at n = 100 / 200 / 400"
          [ $((a200 - a100)) -gt 0 ] || die applied-sfnfactory "could not measure: the cost does not grow ($a100 / $a200)"
          [ $((100 * (a400 - a200))) -le $((201 * (a200 - a100))) ] \
            || die applied-sfnfactory "the applied stratum over n refused values grows faster than linear: $a100 / $a200 / $a400 at n = 100 / 200 / 400"
          [ "$a400" -lt "$b400" ] \
            || die applied-sfnfactory "a refused sighting pays the static classing: $a400 thunks, the static read alone $b400"
          # Two classes at one key, each shared by every host, cost a constant per host whether the mint
          # takes the values or not: a class is its representative's own row, never a closure over the rest.
          for arm in applied-mixed-w16 applied-fnmixed; do
            appliedAt "$arm" 50; m1=$thunks
            appliedAt "$arm" 100; m2=$thunks
            appliedAt "$arm" 200; m3=$thunks
            echo "$arm: thunks $m1 / $m2 / $m3 at n = 50 / 100 / 200"
            [ $((100 * (m3 - m2))) -le $((210 * (m2 - m1))) ] \
              || die "$arm" "thunks grow faster than linear in hosts: $m1 / $m2 / $m3 at n = 50 / 100 / 200"
          done

          # den-hoag-named-include-instance-bodies-sfkyy: what a static graphFacts reader pays per include
          # site, each shape less the include-free control, between 16 / 32 / 64 / 128 aspects. Linear, and
          # the same on all three evaluators at this lock: 1765 thunks per named site and 2218 per anonymous
          # one, so one more thunk per site reds.
          # The figure carries the type's own per-element cost, so a pin that moves it re-anchors the bound.
          for shape in named anon none; do
            for k in 16 32 64 128; do
              appliedAt "static-sites-$shape" "$k"
              eval "ss_''${shape}_$k=$thunks"
            done
          done
          for shape in named anon; do
            bound=$([ "$shape" = named ] && echo 1765 || echo 2218)
            per=""
            for iv in 16:32 32:64 64:128; do
              k1=''${iv%:*} k2=''${iv#*:}
              eval "d=\$(((ss_''${shape}_$k2 - ss_none_$k2) - (ss_''${shape}_$k1 - ss_none_$k1)))"
              [ "$d" -gt 0 ] || die "static-site-$shape" "could not measure: a site costs nothing from $k1 to $k2 aspects ($d)"
              [ $((d % (k2 - k1))) = 0 ] || die "static-site-$shape" "the per-site cost is not linear from $k1 to $k2 aspects: $d thunks over $((k2 - k1)) sites"
              per="$per $((d / (k2 - k1)))"
            done
            echo "static-site-$shape: a site costs$per thunks over 16 / 32 / 64 more aspects"
            for p in $per; do
              [ "$p" -le "$bound" ] \
                || die "static-site-$shape" "a static $shape include site costs more than $bound thunks:$per"
            done
          done

          # Three things keep an aspect cheap in lib/types.nix. The type of `includes` is built once per
          # configuration (`fullIncludes`). An aspect has two modules, and only one of them states the
          # free-form type and the type of `includes`. The guard's member is built once per type
          # (`includesElemTypeOver`).
          # What one more aspect costs under a framework that adds an option to every aspect: including
          # nothing (`lists`) and including one guard record (`guard`), between 16 / 32 / 64 aspects. The
          # whole aspect is counted, with no control taken off, because an include-free control pays for
          # the same types. Undoing any of the three reds. The
          # bounds are the figures of upstream Nix, Determinate and Lix alike.
          for shape in lists guard; do
            bound=$([ "$shape" = lists ] && echo 2047 || echo 4109)
            for k in 16 32 64; do
              appliedAt "static-sites-$shape" "$k"
              eval "it_$k=$thunks"
            done
            per=""
            for iv in 16:32 32:64; do
              k1=''${iv%:*} k2=''${iv#*:}
              eval "d=\$((it_$k2 - it_$k1))"
              [ "$d" -gt 0 ] || die "include-types-$shape" "could not measure: an aspect costs nothing from $k1 to $k2 aspects ($d)"
              [ $((d % (k2 - k1))) = 0 ] || die "include-types-$shape" "the per-aspect cost is not linear from $k1 to $k2 aspects: $d thunks over $((k2 - k1)) aspects"
              per="$per $((d / (k2 - k1)))"
            done
            echo "include-types-$shape: an aspect costs$per thunks over 16 / 32 more aspects"
            for p in $per; do
              [ "$p" -le "$bound" ] \
                || die "include-types-$shape" "an aspect costs more than $bound thunks:$per"
            done
          done

          # A guard carrier's nested positions read each winner as module config (lib/guard.nix `pushDown`):
          # what one more nested aspect key costs an ordinary carrier, which holds no residual property, over
          # 16 / 64 / 256 keys, on three counters, pinned EXACTLY per evaluator family, as gen-merge's
          # redeclaration-cost pins are: any growth reds, and so does a fall, which re-anchors the pin. Each pin is
          # the counter's rise over 48 keys, then over 192 (thunks, function calls, primop calls). Thunks are 110 per
          # key on all three. Nix and Determinate: 125 calls and 70 primop calls per key. Lix: its call figures grow
          # by about 1% over the range (main's do too), so the later slope is also held within 2% of the first.
          # At the original gate, Nix read 119 / 137 / 74 per key. The receiver added 3 / 3 / 2, under the 5 / 11 / 5 admitted
          # for it (gate of den-hoag-8swh0, OQ-A2). Reading every winner through the push-down, rather than testing
          # for a marker first, read 126 / 143 / 77 then, and reds. A definition's undeclared keys were filtered
          # by a function per key; they are now taken with one `removeAttrs`: 9 / 14 / 5 fewer per key.
          # 3 function calls and 1 primop more per key than 132 and 73: whether the type of an aspect taken by its value put the key there.
          # 2 thunks fewer per key than 112: the binding in `kindOf`, above at guard-success-path; the key is asked twice.
          nestedFamily=$(nix-instantiate --version | sed -n 1p | sed -nE 's/^nix-instantiate \((Determinate|Lix|Nix)[ ,)].*/\1/p')
          [ -n "$nestedFamily" ] || die guard-nested-carrier "could not measure: no evaluator family of Nix, Determinate and Lix in '$(nix-instantiate --version | sed -n 1p)'"
          case "$nestedFamily" in
            Lix) nestedPins="nrThunks:5664:22656 nrFunctionCalls:6744:27392 nrPrimOpCalls:3684:14944" ;;
            *) nestedPins="nrThunks:5664:22656 nrFunctionCalls:6480:25920 nrPrimOpCalls:3552:14208" ;;
          esac
          nestedAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm guard-nested-carrier "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die guard-nested-carrier "n=$1: expected exit 0, got $rc"
            [ "$val" = "$1" ] || die guard-nested-carrier "n=$1: expected $1 nested keys, got '$val'"
            [ -s "$TMPDIR/stats" ] || die guard-nested-carrier "n=$1: could not measure, no statistics written"
            for c in nrThunks nrFunctionCalls nrPrimOpCalls; do
              v=$(sed -n "s/.*\"$c\": *\([0-9][0-9]*\).*/\1/p" "$TMPDIR/stats")
              [ -n "$v" ] || die guard-nested-carrier "n=$1: could not measure, no $c in the statistics"
              eval "nc_''${c}_$1=$v"
            done
          }
          nestedAt 16
          nestedAt 64
          nestedAt 256
          for pin in $nestedPins; do
            ctr=''${pin%%:*} rest=''${pin#*:}
            p1=''${rest%:*} p2=''${rest#*:}
            eval "d1=\$((nc_''${ctr}_64 - nc_''${ctr}_16)) d2=\$((nc_''${ctr}_256 - nc_''${ctr}_64))"
            [ "$d1" -gt 0 ] && [ "$d2" -gt 0 ] || die guard-nested-carrier "could not measure: a nested key costs no $ctr ($d1, $d2)"
            echo "guard-nested-carrier: $nestedFamily $ctr $d1 over 48 keys, $d2 over 192 (pins $p1, $p2)"
            [ $((100 * d2 * 48)) -le $((102 * d1 * 192)) ] \
              || die guard-nested-carrier "$ctr per nested key grows with the key count: $d1 over 48 keys, then $d2 over 192"
            [ "$d1" = "$p1" ] && [ "$d2" = "$p2" ] \
              || die guard-nested-carrier "$nestedFamily: a nested key's $ctr moved: $d1 over 48 keys and $d2 over 192, pinned at $p1 and $p2"
          done

          # den-hoag-qxip5: the declared abort (identity design §4 row 4). Each cell dies on the
          # evaluator's stack-overflow channel, which Nix, Determinate ("stack overflow; max-call-depth
          # exceeded") and Lix ("stack overflow (possible infinite recursion)") all print; a value, an
          # exit 0 or a death on another channel (a throw, the memory cap) fails the cell. Rung 2's `==`
          # walks attributes in symbol-interning order (R7), so each cell runs under a wrapper parsed
          # before the cells file that interns `includes` first: the unfolding reads 256 nodes with `T`
          # first, and the abort it asserts no longer rests on which name the cells file mentions first.
          echo "let pin = { includes = null; }; in builtins.seq pin (import $cells)" > "$TMPDIR/includes-first.nix"
          for arm in named-cycle named-unfolding; do
            cellsFile=$TMPDIR/includes-first.nix evalArm "$arm"
            [ "$rc" -ne 0 ] || die "$arm" "expected the declared abort, got exit 0 and '$val'"
            grep -q 'stack overflow' "$TMPDIR/err" \
              || die "$arm" "expected a stack overflow (exit $rc), got: $(grep error "$TMPDIR/err" | head -2)"
          done
          echo "named-content-abort: named-cycle and named-unfolding die on the stack-overflow channel"

          # P1's residue at the static join (declared): beside a static class at its key, the join reads the
          # applied value's digest and every static member's, so an uncatchable leaf in either aborts it,
          # though the rung says apart on the attribute count; without the static class it reads `false`.
          # The abort is a missing attribute, which `tryEval` cannot catch.
          evalArm applied-apart-leaf-control
          [ "$rc" -eq 0 ] && [ "$val" = "false" ] \
            || die applied-apart-leaf-control "expected exit 0 and false, got $rc and '$val'"
          for arm in applied-apart-leaf applied-static-leaf; do
            evalArm "$arm"
            [ "$rc" -ne 0 ] || die "$arm" "expected the declared abort, got exit 0 and '$val'"
            grep -q "attribute 'nope' missing" "$TMPDIR/err" \
              || die "$arm" "expected the missing-attribute channel (exit $rc), got: $(grep error "$TMPDIR/err" | head -2)"
          done
          echo "applied-apart-leaf: beside a static class the join reads the fired and the static digests and dies on the declared channel; alone, false"

          # lib/children.nix's cost (den-hoag-children-bundle-node-zww0n). childrenAt <arm> <n> [lib] runs
          # `children-site-<arm>` at n sites over `lib` (default: this library) and leaves `thunks` set.
          childrenAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            libSrc=''${3:-$libSrc} evalArm "children-site-$1" "$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            want=1
            [ "$1" = none ] && want=0
            [ "$rc" -eq 0 ] || die "children-$1" "n=$2: expected exit 0, got $rc"
            [ "$val" = "$want" ] || die "children-$1" "n=$2: expected $want bundle nodes, got '$val'"
            [ -s "$TMPDIR/stats" ] || die "children-$1" "n=$2: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die "children-$1" "n=$2: could not measure, no nrThunks in the statistics"
          }
          # What an evaluation that never reads the exports pays for them: this library against itself with
          # lib/children.nix and its two bindings in lib/default.nix removed, at 4 and 16 sites. The binding is
          # per instantiation, so it is the same at both sizes (3 thunks on all three evaluators).
          libBase=$TMPDIR/lib-base
          cp -r "$libSrc" "$libBase"
          chmod -R u+w "$libBase"
          rm "$libBase/children.nix"
          sed -i -e '/^  childrenModule = import \.\/children\.nix {$/,/^  };$/d' \
            -e '/^  inherit (childrenModule) childrenOf childBundle;$/d' "$libBase/default.nix"
          left=$(grep -c 'childrenModule' "$libBase/default.nix" || true)
          cut=$(($(wc -l < "$libSrc/default.nix") - $(wc -l < "$libBase/default.nix")))
          [ "$left" = 0 ] && [ "$cut" = 6 ] \
            || die children-no-reader "could not measure: the baseline library still binds lib/children.nix ($left left, $cut lines cut)"
          childrenAt none 4 "$libBase"; b1=$thunks
          childrenAt none 4; h1=$thunks
          childrenAt none 16 "$libBase"; b2=$thunks
          childrenAt none 16; h2=$thunks
          r1=$((h1 - b1)); r2=$((h2 - b2))
          echo "children-no-reader: an evaluation that never reads the exports pays $r1 / $r2 thunks for them at 4 / 16 sites"
          [ "$r1" = "$r2" ] || die children-no-reader "the unread exports cost per node: $r1 / $r2 thunks at 4 / 16 sites"
          [ "$r1" -le 3 ] || die children-no-reader "the unread exports cost more than 3 thunks per instantiation: $r1"
          # One bundle node over n sites, and its per-site increment against the framework-written twin's.
          # The residue is the door per call, the parent's stamp re-derived through the mint, its coordinate
          # and the walk's checks: 124 thunks per site, flat, so each slope is linear and the difference is
          # bounded at exactly that. A ratio to the twin would move whenever both sides get cheaper.
          for arm in gen twin; do
            childrenAt "$arm" 4; t4=$thunks
            childrenAt "$arm" 8; t8=$thunks
            childrenAt "$arm" 16; t16=$thunks
            eval "''${arm}1=$((t8 - t4)) ''${arm}2=$((t16 - t8))"
          done
          echo "children-site: gen $gen1 / $gen2 against the twin's $twin1 / $twin2 thunks over 4 / 8 more sites"
          [ "$twin1" -gt 0 ] || die children-site "could not measure: the twin costs nothing per site ($twin1)"
          [ $((100 * gen2)) -le $((202 * gen1)) ] \
            || die children-site "the bundle's per-site cost grows with sites: $gen1 / $gen2 thunks over 4 / 8 more sites"
          echo "children-site: the bundle costs $((gen1 - twin1)) / $((gen2 - twin2)) thunks more than the twin over 4 / 8 more sites"
          [ $((gen1 - twin1)) -le $((4 * 124)) ] && [ $((gen2 - twin2)) -le $((8 * 124)) ] \
            || die children-site "the bundle costs more than 124 thunks per site above the twin: $gen1 / $gen2 against $twin1 / $twin2 over 4 / 8 more sites"

          # den-hoag-12kb5 U1: `facts.registry` is linear in nesting depth. registryAt <d> runs
          # `registry-depth` at depth d and leaves `thunks` set, read as above.
          registryAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm registry-depth "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die registry-depth "d=$1: expected exit 0, got $rc"
            [ "$val" = "$1" ] || die registry-depth "d=$1: expected $1 registry keys, got '$val'"
            [ -s "$TMPDIR/stats" ] || die registry-depth "d=$1: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die registry-depth "d=$1: could not measure, no nrThunks in the statistics"
          }
          registryAt 1; r1=$thunks
          registryAt 10; r10=$thunks
          registryAt 80; r80=$thunks
          echo "registry-depth: thunks $r1 / $r10 / $r80 at d = 1 / 10 / 80"
          [ "$r10" -gt "$r1" ] || die registry-depth "could not measure: no growth from d = 1 to d = 10 ($r1 / $r10 thunks)"
          # Deltas from the d = 1 baseline, so the constant term cancels: linear in depth, the slope over
          # 10..80 equals the slope over 1..10, and a registry re-reading each entry's ancestors adds d(d+1)/2.
          # Measured 1910/2117/3727 (both slopes 23/level, x3); one thunk per entry-ancestor pair adds ~40/level to slope 2: slack 1/level.
          [ $((9 * (r80 - r10))) -le $((70 * (r10 - r1) + 630)) ] \
            || die registry-depth "the registry grows faster than linear in depth: $r1 / $r10 / $r80 thunks at d = 1 / 10 / 80"

          # den-hoag-qkzaz: the containment is quadratic in depth, never more. depthAt <n> runs
          # `containment-depth` on a chain of n entities and leaves `thunks` set, read as above.
          depthAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm containment-depth "$1"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die containment-depth "n=$1: expected exit 0, got $rc"
            [ "$val" = "$1" ] || die containment-depth "n=$1: expected $1 entities, got '$val'"
            [ -s "$TMPDIR/stats" ] || die containment-depth "n=$1: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die containment-depth "n=$1: could not measure, no nrThunks in the statistics"
          }
          depthAt 25; c1=$thunks
          depthAt 50; c2=$thunks
          depthAt 100; c3=$thunks
          depthAt 200; c4=$thunks
          echo "containment-depth: thunks $c1 / $c2 / $c3 / $c4 at n = 25 / 50 / 100 / 200"
          # The derived view holds the chain's n(n-1)/2 (ancestor, descendant) pairs, so the cost may be
          # quadratic in depth: each doubling's increment at most 4x the one before, which a quadratic with
          # a positive linear term stays under. The increments grow 3.19x and 3.49x, the same counts on all
          # three evaluators. Re-walking the chain per entity or per (scope, descendant) pair is cubic: the
          # descendant check testing every key of the descendant against its levels reads 6.28x and 7.16x.
          [ $((c2 - c1)) -gt 0 ] || die containment-depth "could not measure: no growth from n = 25 to 50 ($c1 / $c2)"
          [ $((c3 - c2)) -le $((4 * (c2 - c1))) ] && [ $((c4 - c3)) -le $((4 * (c3 - c2))) ] \
            || die containment-depth "thunks grow faster than quadratic in depth: $c1 / $c2 / $c3 / $c4 at n = 25 / 50 / 100 / 200"

          # den-hoag-vt1wn (lib/walk.nix): H3 keeps its finite answer, and the walk's open limitations
          # (S1, S3, S4) still die on the stack-overflow channel, which tryEval cannot contain, so each
          # is witnessed in its own process. A limitation that answers fails its cell: it is never
          # counted fixed.
          evalArm walk-h3
          [ "$rc" -eq 0 ] && [ "$val" = '"root,root/c,root/c/c;0;total"' ] \
            || die walk-h3 "expected exit 0 and H3's three nodes, no edge, total, got $rc and '$val'"
          evalArm walk-h3-flatten
          [ "$rc" -eq 0 ] && [ "$val" = '"root,root/c,root/c/c"' ] \
            || die walk-h3-flatten "expected exit 0 and H3's three keys, got $rc and '$val'"
          for shape in s1-1 s1-2 s1-3 s1-4 s3-flatten s3-graphFacts s4-flatten s4-graphFacts; do
            evalArm walk-exception "$shape"
            [ "$rc" -ne 0 ] || die "walk-exception $shape" "expected the declared abort, got exit 0 and '$val'"
            grep -q 'stack overflow' "$TMPDIR/err" \
              || die "walk-exception $shape" "expected a stack overflow (exit $rc), got: $(grep error "$TMPDIR/err" | head -2)"
          done
          echo "walk: H3 answers its three nodes; S1, S3 and S4 die on the stack-overflow channel"

          # den-hoag-04woi: a nested aspect named like a record marker is decided structurally, and the six
          # reads those tests sit on cost what main's cost. Each row's four counters are frozen per evaluator
          # family. Each gc.totalBytes ceiling keeps the maximum of the previous bound,
          # the hosted diagnostic (52142412429) and the local Merge 1c244ac7 reading. The spy label has fixed length. Thunks, calls
          # and primops retain their own measured limits. A rise above any ceiling fails the cell.
          rnFamily=$(nix-instantiate --version | sed -n 1p | sed -nE 's/^nix-instantiate \((Determinate|Lix|Nix)[ ,)].*/\1/p')
          [ -n "$rnFamily" ] || die reserved-nested-normal "could not measure: no evaluator family of Nix, Determinate and Lix in '$(nix-instantiate --version | sed -n 1p)'"
          # <row>:<nrThunks>:<gc.totalBytes>:<nrFunctionCalls>:<nrPrimOpCalls>
          case "$rnFamily" in
            Nix) rnPins="direct:6674:399856:3640:2296 include:8221:503744:4918:3185 guard:6375:390256:3244:2423 ref:5826:356496:2890:1743 carry:12798:761616:8284:5325 inline:13613:803872:8844:5840" ;;
            Determinate) rnPins="direct:6674:648944:3641:2296 include:8221:790272:4919:3185 guard:6375:652496:3245:2423 ref:5826:616784:2891:1743 carry:12798:1092432:8285:5325 inline:13613:1214800:8845:5840" ;;
            Lix) rnPins="direct:6674:466864:3666:2309 include:8221:585312:4944:3198 guard:6375:434864:3270:2436 ref:5826:407344:2916:1756 carry:12798:881152:8310:5338 inline:13613:949184:8870:5853" ;;
          esac
          for pin in $rnPins; do
            row=''${pin%%:*} rest=''${pin#*:}
            case "$row" in
              direct) want='{ success = true; value = "p/normal"; }' ;;
              include) want='{ success = true; value = "p/includes/[\"a:3\",\"aspects\",\"p\",\"includes\",0]"; }' ;;
              guard) want=true ;;
              ref) want='"p"' ;;
              carry) want='[ "p/normal" 1 ]' ;;
              inline) want='[ "q/includes/[\"a:3\",\"aspects\",\"q\",\"includes\",0]/normal" 1 ]' ;;
            esac
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            evalArm reserved-nested-normal "$row"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die reserved-nested-normal "$row: expected exit 0, got $rc"
            [ "$val" = "$want" ] || die reserved-nested-normal "$row: expected $want, got '$val'"
            [ -s "$TMPDIR/stats" ] || die reserved-nested-normal "$row: could not measure, no statistics written"
            line="reserved-nested-normal: $rnFamily $row"
            for ctr in nrThunks totalBytes nrFunctionCalls nrPrimOpCalls; do
              ceil=''${rest%%:*} rest=''${rest#*:}
              v=$(sed -n "s/.*\"$ctr\": *\([0-9][0-9]*\).*/\1/p" "$TMPDIR/stats")
              [ -n "$v" ] || die reserved-nested-normal "$row: could not measure, no $ctr in the statistics"
              line="$line $ctr $v (main $ceil)"
              [ "$v" -le "$ceil" ] || die reserved-nested-normal "$rnFamily $row: $ctr $v exceeds main's $ceil"
            done
            echo "$line"
          done

          # A missing attribute beside a guard (ci/fixtures/process-wrong-aspect.nix): it ends the evaluation of who reads the
          # aspect, and of nobody else. In a set the type meets it where it looks for lists and functions (lib/types.nix
          # `positionsOf`), so there it ends the five fields too: a limitation, and a cell that answers is never counted fixed.
          wrongAspect() { cellsFile=${./fixtures}/process-wrong-aspect.nix evalArm "$1"; }
          missed() {
            [ "$rc" -ne 0 ] || die "$1" "expected a missing attribute, got exit 0 and '$val'"
            grep -q "attribute 'nope' missing" "$TMPDIR/err" \
              || die "$1" "expected the missing-attribute channel (exit $rc), got: $(grep error "$TMPDIR/err" | head -2)"
          }
          for arm in function:misses function:misses-in-a-function function-for-pens:misses set:misses-in-a-function; do
            wrongAspect "$arm:fields"
            [ "$rc" -eq 0 ] && [ "$val" = true ] \
              || die "$arm:fields" "expected exit 0 and the fields as beside a right aspect, got $rc and '$val'"
          done
          for arm in function:misses function:misses-in-a-function function-for-pens:misses set:misses; do
            wrongAspect "$arm:entry"
            missed "$arm:entry"
            wrongAspect "$arm:other"
            [ "$rc" -eq 0 ] && [ "$val" = '[ ]' ] || die "$arm:other" "expected exit 0 and nothing, got $rc and '$val'"
          done
          wrongAspect set:misses:fields
          missed set:misses:fields
          echo "beside-a-missing-attribute: a function's ends who reads the aspect; a set's ends the five fields too"

          # A holder mints once. Each distinct suffix binding mints once more, even with many routes.
          plainPoint() {
            local arm=$1 size=$2 width=$3 targets=$4 prefix count
            cellsFile=$plainCells evalArm "$arm" "$size"
            [ "$rc" -eq 0 ] || die "$arm" "n=$size: exit $rc"
            prefix="[ $width $targets $targets $targets true "
            case "$val" in
              "$prefix"*) ;;
              *) die "$arm" "n=$size: expected $prefix..., got $val" ;;
            esac
            count=$(grep -c "^trace: $label\$" "$TMPDIR/err") || die "$arm" "n=$size: cannot count mints"
            [ "$count" -eq "$((width + targets))" ] \
              || die "$arm" "n=$size: expected $width holders + $targets targets, counted $count mints"
          }
          for width in 1 2 4 8 16; do
            plainPoint width-equal "$width" "$width" 1
            plainPoint width-distinct "$width" "$width" "$width"
          done
          for depth in 1 5 10 20 40; do
            plainPoint depth-one "$depth" 1 1
            plainPoint depth-many "$depth" 30 30
            plainPoint depth-diamond "$depth" 2 1
          done

          namespaceRead() {
            cellsFile=${./fixtures}/process-namespace.nix evalArm "$1" "$2"
            [ "$rc" = 0 ] && [ "$val" = true ] || die namespace "$1 $2: exit $rc, value $val, $(cat "$TMPDIR/err")"
          }
          namespaceWarnings() {
            namespaceRead "$1" "$2"
            count=$(sed -n '/gen-aspects: namespace /p' "$TMPDIR/err" | wc -l)
            [ "$count" = "$3" ] || die namespace "$1 $2: expected $3 warnings, got $count"
          }
          for key in sibling from nested exists cycle; do namespaceRead "$key" 0; done
          for key in gap-function gap-replaced gap-text; do namespaceWarnings "$key" 0 1; done
          namespaceWarnings slash 0 0
          namespaceWarnings one three 0
          namespaceWarnings first three 1
          namespaceWarnings all three 3
          namespaceWarnings all one 1
          namespaceWarnings all none 0
          # The same 48 nested pairs cross two more boundaries at each step.
          for depth in 2 4 6; do
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            namespaceRead chain "$depth"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die namespace "missing statistics at depth $depth"
            echo "namespace: $depth re-exports, $thunks thunks"
            case "$depth" in
              # The walk opens no `description` and no `name` of a typed aspect: their declared type holds no aspect.
              # Less than 185688, which opened them. An aspect that is placed by its value is asked whether it stands where it was
              # declared (lib/types.nix), 96 of the step; the rest over 178425 and 9118 is what the type says of each aspect (lib/typed-with.nix).
              2) first=$thunks; [ "$first" = 179250 ] || die namespace "expected 179250 thunks" ;;
              4) step=$((thunks - first)); [ "$step" = 9228 ] || die namespace "expected 9228 more thunks" ;;
              6) [ "$((thunks - first))" = "$((2 * step))" ] || die namespace "nonlinear re-export cost" ;;
            esac
          done

          # den-hoag-m4ows: the inner functions of one instance are linear, in one list (`-list`) or each in an
          # inline content of its own (`-inline`). Each part is read once, so `n` parts for two users are 2n
          # reached and 2n read (a site for each part reads 2n * n), and a part costs what a part costs at every
          # width: from 64 to 128 at most 5 % more thunks each than from 8 to 16.
          innerAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            cellsFile=$innerPartCells evalArm "$1" "$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" -eq 0 ] || die "$1" "$2 parts: expected exit 0, got $rc"
            [ "$val" = "[ $((2 * $2)) $((2 * $2)) ]" ] || die "$1" "$2 parts: expected $((2 * $2)) parts reached and read once each, got '$val'"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die "$1" "$2 parts: could not measure, no thunk count in the statistics"
          }
          for arm in inner-parts-list inner-parts-inline; do
            innerAt "$arm" 8; ip8=$thunks
            innerAt "$arm" 16; ip16=$thunks
            innerAt "$arm" 64; ip64=$thunks
            innerAt "$arm" 128; ip128=$thunks
            echo "$arm: $(((ip16 - ip8) / 8)) thunks per part from 8 to 16, $(((ip128 - ip64) / 64)) from 64 to 128"
            [ $((ip16 - ip8)) -gt 0 ] || die "$arm" "could not measure: 8 more parts cost nothing"
            [ $(((ip128 - ip64) * 100)) -le $(((ip16 - ip8) * 8 * 105)) ] \
              || die "$arm" "the cost of a part grows with the parts: $((ip16 - ip8)) thunks for 8 more at 8, $((ip128 - ip64)) for 64 more at 64"
          done

          # A key of an aspect that does not open. Who does not use the aspect is served without a word, also where a warning
          # aborts; the explicit read of the graph says the key once.
          export unopenedCells=${./.}/fixtures/process-unopened-keys.nix
          unopenedAt() { cellsFile=$unopenedCells evalArm "$1" "''${2:-0}"; }
          warned() { grep -c 'warning: gen-aspects' "$TMPDIR/err" || true; }
          # with a warning made an abort
          strictly() {
            NIX_CONFIG="''${NIX_CONFIG:-}"$'\nabort-on-warn = true' "$@"
          }
          served4='[ [ "other" ] [ "other" ] [ "other" ] [ "other" ] ]'
          unopenedAt unopened-served
          [ "$rc" = 0 ] && [ "$val" = "$served4" ] || die unopened-served "exit $rc, value '$val', $(cat "$TMPDIR/err")"
          w=$(warned); [ "$w" = 0 ] || die unopened-served "expected no warning, counted $w"
          strictly unopenedAt unopened-served
          [ "$rc" = 0 ] && [ "$val" = "$served4" ] || die unopened-served "under abort-on-warn: exit $rc, value '$val'"
          unopenedAt unopened-said
          [ "$rc" = 0 ] && [ "$val" = 3 ] || die unopened-said "exit $rc, value '$val'"
          w=$(warned); [ "$w" = 1 ] || die unopened-said "expected one warning, counted $w"
          strictly unopenedAt unopened-said
          [ "$rc" != 0 ] || die unopened-said "abort-on-warn did not reach the cell, so it proves nothing above"
          unopenedAt unopened-aspect-served
          [ "$rc" = 0 ] && [ "$val" = '[ "other" ]' ] || die unopened-aspect-served "exit $rc, value '$val', $(cat "$TMPDIR/err")"
          w=$(warned); [ "$w" = 0 ] || die unopened-aspect-served "expected no warning, counted $w"
          strictly unopenedAt unopened-aspect-served
          [ "$rc" = 0 ] || die unopened-aspect-served "under abort-on-warn: exit $rc"
          unopenedAt unopened-aspect-said
          [ "$rc" = 0 ] && [ "$val" = 2 ] || die unopened-aspect-said "exit $rc, value '$val'"
          w=$(warned); [ "$w" = 1 ] || die unopened-aspect-said "expected one warning, counted $w"
          echo "unopened: who does not use the aspect is served with no warning, also under abort-on-warn; graphFacts warns once"

          # LIMIT. Of two faults of one aspect the second may be one that nothing catches. Alone the first is refused to who
          # uses the aspect; to know what else stands there the walk goes on, and meets the second.
          unopenedAt unopened-alone
          [ "$rc" = 0 ] && [ "$val" = '[ "other" ]' ] || die unopened-alone "exit $rc, value '$val'"
          unopenedAt unopened-then-abort
          [ "$rc" != 0 ] || die unopened-then-abort "expected the abort, got '$val': lift the limit, and the README's sentence"
          grep -q 'the later key' "$TMPDIR/err" || die unopened-then-abort "expected the author's abort, got: $(grep error "$TMPDIR/err" | head -2)"
          echo "unopened: a later key that aborts ends the process (a limit)"
          # LIMIT. Beside such a key an edited aspect is asked for its own keys, and a set that holds itself has no end.
          unopenedAt unopened-endless
          [ "$rc" != 0 ] || die unopened-endless "expected the overflow, got '$val': lift the limit, and the README's sentence"
          grep -q 'stack overflow' "$TMPDIR/err" || die unopened-endless "expected a stack overflow, got: $(grep error "$TMPDIR/err" | head -2)"
          echo "unopened: a set that holds itself at a key of an edited aspect overflows (a limit)"

          # A package that a declared option is set to holds itself and is not entered; to enter it ends the process for every
          # host, which nothing catches. LIMIT: nothing tells another named set that holds itself from a set with an end.
          unopenedAt option-package
          [ "$rc" = 0 ] && [ "$val" = '{ h1 = [ "us" ]; h2 = [ "other" ]; h3 = [ "ed/good" ]; }' ] \
            || die option-package "exit $rc, value '$val', $(grep error "$TMPDIR/err" | head -2)"
          unopenedAt option-endless
          [ "$rc" != 0 ] || die option-endless "expected the overflow, got '$val': lift the limit, and the README's sentence"
          grep -q 'stack overflow' "$TMPDIR/err" || die option-endless "expected a stack overflow, got: $(grep error "$TMPDIR/err" | head -2)"
          # An option's value is its reader's alone: a package whose build data aborts is served unread, and ends who reads it.
          unopenedAt option-aborts-unread
          [ "$rc" = 0 ] && [ "$val" = '{ h1 = [ "us" ]; h2 = [ "other" ]; h3 = [ "ed/good" ]; }' ] \
            || die option-aborts-unread "exit $rc, value '$val', $(grep error "$TMPDIR/err" | head -2)"
          unopenedAt option-aborts-read
          [ "$rc" != 0 ] || die option-aborts-read "expected the abort, got '$val'"
          grep -q "the package's own" "$TMPDIR/err" || die option-aborts-read "expected the author's abort, got: $(grep error "$TMPDIR/err" | head -2)"
          echo "option: a package that aborts is served unread, and ends who reads it with its own error"
          echo "option: a package is served to every host; another named set that holds itself overflows (a limit)"

          # A description with two values that nobody reads is no reason to walk the tree again: what it costs is the same
          # beside 50 aspects and beside 200.
          describedAt() {
            rm -f "$TMPDIR/stats"
            export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
            unopenedAt "$1" "$2"
            unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
            [ "$rc" = 0 ] && [ "$val" = '[ "ed" ]' ] || die "$1" "$2 aspects: exit $rc, value '$val'"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die "$1" "$2 aspects: could not measure, no nrThunks in the statistics"
          }
          for k in 50 200; do
            describedAt description-once "$k"; o=$thunks
            describedAt description-twice "$k"; eval "twice_$k=$((thunks - o))"
          done
          # shellcheck disable=SC2154
          echo "unread description: $twice_50 thunks beside 50 aspects, $twice_200 beside 200"
          # shellcheck disable=SC2154
          [ "$twice_50" -gt 0 ] || die description-twice "could not measure: a second value costs nothing"
          [ "$twice_50" = "$twice_200" ] || die description-twice "the tree is walked again: $twice_50 thunks beside 50 aspects, $twice_200 beside 200"

          # The judgement of a plain definition beside a guard is paid by such an aspect alone, and there only
          # for an undeclared key. Thunks over 8 more aspects, twice that over 16, pinned exactly. The last
          # shape read 11664 before the judgement existed.
          # Of these, 1 for each aspect asks whether any has several definitions, and 11 for an aspect that has are the
          # question which of them stand for whom (`partsAt`). A further 10 for each aspect, and 27 for one with a guard,
          # are the walk that keeps for each receiver which copy of an aspect it took first, and where it stands.
          # `no-guard` reads 162 thunks less for each aspect than 27944: the walk opens neither the `description` nor the
          # `name` of the aspect and of its `ns`, by their declared type.
          # The three shapes with a law of several definitions read one thunk less for each aspect than 17896, 11376 and
          # 12048: the binding in `kindOf`, above at guard-success-path. Those with a guard read 5, 4, 2 and 1 less for each aspect
          # than 9568, 17888, 11368 and 12040: what is asked of a body, there too.
          # `no-guard` reads 13 more for each aspect, which has one nested, than 26648: what the type says of each (lib/typed-with.nix).
          # `taken-deep` counts the levels of one aspect that is taken beside a guard, not aspects: what an edit wrote is asked of the whole of it once.
          for pin in no-guard:26752 one-guard:9528 two-guards:17856 beside:11352 beside-nested:12032 taken-deep:17568; do
            shape=''${pin%:*} p=''${pin#*:}
            for k in 8 16 32; do
              rm -f "$TMPDIR/stats"
              export NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats"
              cellsFile=${./fixtures}/process-guard-plain.nix evalArm "$shape" "$k"
              unset NIX_SHOW_STATS NIX_SHOW_STATS_PATH
              [ "$rc" = 0 ] && [ "$val" = true ] || die guard-plain "$shape $k: exit $rc, value $val, $(cat "$TMPDIR/err")"
              v=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
              [ -n "$v" ] || die guard-plain "$shape $k: could not measure, no nrThunks in the statistics"
              eval "gp_$k=$v"
            done
            d1=$((gp_16 - gp_8)) d2=$((gp_32 - gp_16))
            [ "$d1" -gt 0 ] || die guard-plain "$shape: could not measure, an aspect costs nothing"
            # the walk over the levels is no exact line, so there 1.05 times it; asked at each level it reads 1.23
            if [ "$shape" = taken-deep ]; then
              [ $((100 * d2)) -le $((210 * d1)) ] || die guard-plain "$shape: not linear, $d1 thunks over 8 levels, then $d2 over 16"
            else
              [ "$d2" = $((2 * d1)) ] || die guard-plain "$shape: not linear, $d1 thunks over 8 aspects, then $d2 over 16"
            fi
            echo "guard-plain: $shape: $d1 thunks over 8 aspects (pin $p)"
            [ "$d1" = "$p" ] || die guard-plain "$shape: moved: $d1 thunks over 8 aspects, pinned at $p"
          done

          # One more aspect with a definition of the host and one of the user, included by every user, costs the same for
          # each user, however many there are: from 64 to 128 at most 1.02x what it costs from 32 to 64, in thunks and in
          # function calls. RED where each user is looked for among all of them (`entityBelow`).
          definitionsFor() {
            cellsFile=${./fixtures}/process-definitions-for-whom.nix countedAt definitions-for-whom "$1:$2"
            # every user's `who`, and of each aspect the host's part once and a part for each user
            [ "$val" = $(($2 + $1 * ($2 + 1))) ] || die definitions-for-whom "$1 aspects, $2 users: $val instances"
          }
          dts="" dcs=""
          for k in 32 64 128; do
            definitionsFor 1 "$k"; dt=$thunks dc=$calls
            definitionsFor 2 "$k"; dts="$dts $((thunks - dt))" dcs="$dcs $((calls - dc))"
          done
          echo "definitions-for-whom: one more aspect costs$dts thunks and$dcs calls at 32 64 128 users"
          for series in "$dts" "$dcs"; do
            read -r d32 d64 d128 <<<"$series"
            [ "$d64" -gt "$d32" ] || die definitions-for-whom "could not measure: 32 more users cost nothing"
            [ $((100 * (d128 - d64))) -le $((102 * 2 * (d64 - d32))) ] \
              || die definitions-for-whom "the cost for a user grows with the users:$series at 32 64 128"
          done

          # What stands below a function in a static list is walked once for each set of cuts that the ways to it have,
          # not for each way. What 24 more links below it cost: with 16 ways of one set at most 1.1x what
          # they cost with 1, where a question for each way reads 1.6x; and with a set for each way, from 16 to 32 ways
          # no more than twice what they grow from 8 to 16.
          linksCost() {
            cutAt "$1short-written" "$2"; short=$thunks
            cutAt "$1long-written" "$2"; links=$((thunks - short))
            [ "$links" -gt 0 ] || die ways "$1, $2 ways: could not measure, 24 more links cost $links"
          }
          linksCost alike 1; one=$links
          linksCost alike 16; alike=$links
          linksCost unlike 8; u8=$links
          linksCost unlike 16; u16=$links
          linksCost unlike 32; u32=$links
          echo "ways: 24 more links cost $one thunks below 1 way and $alike below 16 alike; $u8, $u16 and $u32 below 8, 16 and 32 unlike"
          [ $((100 * alike)) -le $((110 * one)) ] \
            || die ways "what stands below a function is followed for each way that leads to it: $alike thunks for 16 ways against $one for 1"
          [ "$u16" -gt "$u8" ] || die ways "could not measure: 8 more sets of cuts cost nothing"
          [ $((u32 - u16)) -le $((2 * (u16 - u8) * 101 / 100)) ] \
            || die ways "the cost of a set of cuts grows with the sets: $((u16 - u8)) thunks from 8 to 16, $((u32 - u16)) from 16 to 32"

          # 0/0 is a false pass: the runner must have executed every cell above. 128, plus the instance
          # relation's module-question cells (den-hoag-7z9yc (b)): 12 for `unheld-question` and `-said`
          # (2 arms x 2 sizes, with and without) and `-own` (2 sizes, with and without), 4 for
          # `-inert-own` (2 sizes, with and without); plus 4 for the mint's `mint-width` (den-hoag-ftmcn: 2
          # host counts x 2 widths) and 4 for `mint-defs` (2 aspect counts x 2 widths),
          # plus 10 plain width and 15 plain depth points, plus 3 for `cnf-redeclare`, 17 namespace reads,
          # 8 for `inner-parts-list` and `-inline` and 15 for `guard-plain`, plus 48 for the cuts at places
          # (8 shapes at 4 sizes, 2 of them against a twin) and 1 for `twice`,
          # and 10 for the ways to one function (2 chains at 5 counts of ways), and 6 for `definitions-for-whom`,
          # and 4 for what a declared option is set to (`option-package`, `option-endless`, and 2 for a package that aborts),
          # and 13 for a missing attribute beside a guard (`process-wrong-aspect.nix`).
          [ "$ran" = "457" ] || die runner "expected 457 evaluations, ran $ran"
          echo "tests-process: 67 cells, every exit read unpiped, every death on its named channel, every count read" > $out
        ''
        + ''
          cat "$out"
        ''
      );
    };
}
