# Stage-one and stage-two reference-model fixes

The Nutshell reference submodule was updated from
`f5d56d29c65ce60a5442b91ef6b764596f984ff0` (`nutshell-proof`) to upstream
`main`, `92c1e238e445e9348168ec70d872706c9bbc2ebf`, checked on 2026-12-12.
The upstream repository is now named
[ChiRVFormal](https://github.com/iscas-tis/ChiRVFormal).
The old proof-integration branch remains available in Git history.

Only confirmed stage-one/two reference semantics are changed locally:

| Finding | Latest upstream | Local change |
| --- | --- | --- |
| RV64 signed DIV minimum constant | Still uses a Scala `Int` shift, making the exceptional operand `+2^31` | Construct the minimum with `BigInt` before converting to Chisel; correct the same constant in REM |
| C.EBREAK | Descriptor exists, but is absent from the dispatch list and executor | Add it to the RV32C/RV64C dispatch and raise breakpoint, cause 3 |
| C HINT encodings | Zero immediates/shifts and selected `rd=x0` forms are rejected | Admit the specified HINTs through ordinary computational handlers; writes to x0 are already suppressed by `updateDestReg` |

The HINT change preserves the RV32 shift-bit constraint, reserved zero-immediate
C.LUI/C.ADDI16SP encodings, reserved C.ADDIW/C.LWSP/C.LDSP destinations, and
reserved C.JR. Existing C.NOP HINTs remain supported. Upper instruction bits do
not constrain compressed decode.

The DIV repair specifically corrects `DIV(+2^31,-1)` in RV64. The previous
`REM` guard used the same incorrect constant, but its zero result happened to
agree with the required remainder. Tests also cover true signed overflow,
division by zero, mixed signs, RV32 and RV64 word operations.

## Recheck of other recorded differences

These are observations about the upgrade, not additional local fixes:

* **Compressed misalignment:** upstream now checks alignment in shared
  `memRead`/`memWrite`, suppresses faulting memory requests, and prevents the
  compressed load destination update on failure. No local alignment patch.
* **Vectored synchronous traps:** upstream now selects the base address for
  synchronous exceptions in both M and S mode; the old cause-offset code is
  commented out. No local trap-vector patch.
* **Instruction bits in access-fault/breakpoint trap-value fields:** the
  previously identified branches remain in `ExceptionSupport.scala`.
  These stage-three findings are recorded but deliberately not repaired here;
  no current-profile reachability claim is made.
* **Store report data:** upstream masks data to the stated memory width.
  Full-bus equality with the DUT's repeated-byte/halfword/word format is still
  an interface comparison issue, not justification for changing ISA semantics.
* **Address/PC width and internal jump-target representation:** no new local
  normalization or DUT-specific assumptions are added.

## Validation

`Stage12RegressionSpec` exercises the real `RiscvTrans` decoder and next-state
logic, rather than a duplicate software arithmetic/decoder implementation.

* Unmodified upstream: **8 tests, 3 passed, 5 failed**, reproducing RV64 DIV,
  RV32/RV64 C.EBREAK and RV32/RV64 C HINT failures.
* Fixed model: the same **8 tests pass**.
* HINT coverage: 363 RV32 and 395 RV64 distinct compressed encodings, each with
  two upper-halfword values, totaling 1,516 input combinations. All 32 GPRs,
  privilege/CSR state, sequential PC and absence of memory requests are checked.
* Negative controls keep reserved compressed encodings illegal.
* Existing `RVConfigSpec` and RV64 `RiscvCoreSpec` CHIRRTL generation pass.

The tests use Chisel 3.6.0 and Scala 2.12.17. Build caches and the JDK are under
`/home/chensj`; the launcher is limited to four CPUs and a 4 GiB Java heap.

No Nutshell DUT source or generated FIRRTL/Coq snapshot is changed by these
fixes. Existing Coq results refer to their original generated model snapshot;
they do not certify the updated model without regeneration and proof migration.
The latest upstream also changes checker and state APIs. Full Nutshell
integration/elaboration is separate from the standalone reference checks above.

## Specification references

* [M 2.0 division semantics](https://docs.riscv.org/reference/isa/v20240411/unpriv/m-st-ext.html)
* [C 2.0 breakpoint and HINT encodings](https://docs.riscv.org/reference/isa/v20240411/unpriv/c-st-ext.html)
