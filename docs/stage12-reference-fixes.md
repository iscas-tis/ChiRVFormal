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

## 2026-12-16：三阶段 mismatch 复核与 C.SD 地址修复

当前工作树基于 `2a54dfa`，已含 `4faf39e` 的 DIV/REM 常量、C.HINT、C.EBREAK，以及压缩访存统一使用 `memRead`/`memWrite` 的修复。旧冻结证明仍绑定 `f5d56d2`；不能把当前源码修复计为旧证明已覆盖。

新增确认的参考语义缺陷：`C.SD` 解码并构造了偏移，但调用 `memWrite` 时漏加 `imm`。例如 `c.sd x9,8(x8)`、x8=0x1000，应写 0x1008，旧实现写 0x1000。修复为基址加零扩展偏移，与 C.SDSP、C.LD 和普通 SD 的地址计算一致。

回归扩充真实 `RiscvTrans` 测试：RV32 的4种、RV64 的8种整数压缩访存，遍历所有可编码偏移及对齐/非对齐基址；验证地址、请求有效、窄存储有效数据、异常 cause/MTVAL/MEPC、非对齐加载不改 GPR。指令由 ISA 位位置独立编码，不调用实现的 reorder。

分类：

| mismatch | 判断与处理 |
|---|---|
| DIV 常量、C.HINT、C.EBREAK | 参考模型明确错误，当前已有修复，重新执行回归 |
| 压缩访存未对齐策略 | 已改为共用普通访存帮助函数，保持该模型选择的非对齐异常策略；不是要求所有 RISC-V 实现必须采用这一策略 |
| C.SD 偏移丢失 | 本轮补修，属于架构地址错误 |
| 窄存储完整数据总线 | 无效高位表示不同不是 ISA 缺陷，不为匹配 DUT 改架构模型 |
| C.JR/C.JALR bit0 | 参考清零是正确语义，不改成 DUT 内部原始值 |
| signed39/64 地址 | 需区分虚拟地址模式与物理地址实现，不把参考全部地址强制截成39位 |
| BPU/缓冲交接、TLB握手 | DUT/环境协议议题，不是参考指令语义缺陷 |
| 外部取指访问故障 | 当前接口缺少故障输入，属于覆盖能力缺口，尚未补齐；需新增输入、定义故障地址/跨半字取指及异常优先级并连接 DUT。不能伪造现有 inst 位来代替故障输入 |

本轮不修改冻结生成的 FIRRTL/Coq、原 assertion 或既有证明条件。修复后重新生成与证明迁移另行处理。

本轮验证结果：`sbt -J-Xmx8G -J-XX:ActiveProcessorCount=4 "testOnly rvspeccore.core.Stage12RegressionSpec"` 正常退出，10/10 测试通过，新增压缩访存组合共1,152项（RV32 384、RV64 768）。sbt 总耗时129秒，测试执行约110秒。日志保存在 `/mnt/sda/proof/nutshell-coq-work/reference-fixes/regression.log`。未执行新模型的 Coq 重生成或内核检查。

### C.SD 的版本边界核对

C.SD 漏加偏移不是旧冻结模型 f5d56d2 的缺陷：该版本使用 `memWrite(now.reg(cat01(rs1P)) + imm, ...)`。当前合并参考树继承的 `7b30e28` 重构版本才出现漏加偏移，本轮已修复。冻结 Coq 中节点24162明确为基址节点24163加立即数节点23896；`ReferenceCompressedMemoryVirtualAddress.sum_CSD` 证明该地址和。旧条件证明没有通过“偏移必须为0”排除本问题；不能把新参考版本的回归归因于旧证明条件。
