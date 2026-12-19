package rvspeccore.core.spec.instset.csr

import chisel3._
import chisel3.util._
import rvspeccore.core.BaseCore
import rvspeccore.core.spec._
import rvspeccore.core.tool.BitTool._
import rvspeccore.core.RVConfig
import rvspeccore.core.tool.CheckTool

trait CSRSupport extends BaseCore with ExceptionSupport with CheckTool {
  val VAddrBits = if (XLEN == 32) 32 else 39
  val retTarget = Wire(UInt(VAddrBits.W))
  retTarget := DontCare
  def csrRead(addr: UInt): UInt = {
    // Read the value of special registers
    // CSR addr require 12bit
    require(addr.getWidth == 12)
    val has: Bool    = MuxLookup(addr, false.B)(now.privilege.csr.table.map { x => x.info.addr -> true.B })
    val nowCSR: UInt = MuxLookup(addr, 0.U)(now.privilege.csr.table.map { x => x.info.addr -> x.signal })
    val rmask: UInt  = MuxLookup(addr, 0.U)(now.privilege.csr.table.map { x => x.info.addr -> x.info.rmask(config) })
    // printf("[Debug]CSR_READ:(Have:%d, nowCSR:%x, Addr:%x, rmask:%x)\n",has,nowCSR,addr,rmask)
    val rData = WireInit(0.U(XLEN.W))

    def doCSRRead(MXLEN: Int): Unit = {
      // common read
      when(has) {
        rData := (nowCSR(MXLEN - 1, 0) & rmask)
      }.otherwise {
        // all unimplemented CSR registers return 0
        rData := 0.U(MXLEN.W)
      }

      // special read
      switch(addr) {
        is(CSRInfos.mepc.addr, CSRInfos.sepc.addr) {
          // - 3.1.14 Machine Exception Program Counter (mepc)
          // : If an implementation allows IALIGN to be either 16 or 32 (by
          // : changing CSR misa, for example), then, whenever IALIGN=32, bit
          // : mepc[1] is masked on reads so that it appears to be 0.
          when(now.privilege.csr.IALIGN === 32.U(8.W)) {
            rData := Cat(Fill(MXLEN - 2, 1.U(1.W)), 0.U(2.W)) & nowCSR(MXLEN - 1, 0)
          }
        }
      }
    }
    switch(now.privilege.csr.MXLEN) {
      is(32.U(8.W)) { doCSRRead(32) }
      is(64.U(8.W)) { if (XLEN >= 64) { doCSRRead(64) } }
    }

    accessCsr(addr, rData)
    rData
  }

  def csrWrite(addr: UInt, data: UInt): Unit = {
    require(addr.getWidth == 12)
    def UnwritableMask = 0.U(XLEN.W)
    val has: Bool      = MuxLookup(addr, false.B)(now.privilege.csr.table.map { x => x.info.addr -> true.B })
    when(has) {
      // require(mask.getWidth == XLEN)
      // common wirte
      val csrPairs = now.privilege.csr.table.zip(next.privilege.csr.table)
      csrPairs.foreach { case (CSRInfoSignal(info, nowCSR), CSRInfoSignal(_, nextCSR)) =>
        when(addr === info.addr) {
          // printf("[Debug]Find ADDR, %x %x\n", (info.wfn != null).B, (info.wmask != UnwritableMask).B)
          if (info.wse.isDefined && info.wmask(config) != UnwritableMask) {
            val candidate = info.wse.get(config)((nowCSR & ~info.wmask(config)) | (data & info.wmask(config)))
            def assignCandidate(): Unit = {
              nextCSR := candidate
              accessCsr(addr, nextCSR)
            }
            // Only SATP needs this gate; do not replicate it across every CSR.
            if (info eq CSRInfos.satp) {
              val supported = if (XLEN == 64) {
                candidate(63, 60) === 0.U || (config.functions.tlb.B && candidate(63, 60) === 8.U)
              } else { !candidate(31) } // no Sv32 walker is implemented
              when(supported) { assignCandidate() }
            } else { assignCandidate() }

          } else {
            // if write, this will has exception
          }
        }
      }
    }.otherwise {
      // all unimplemented CSR registers return 0
      // printf("[Error]CSR_Write:Not have this reg...\n")
      raiseException(MExceptionCode.illegalInstruction)
    }

    // special wirte
    // ...
  }

  def Mret()(implicit config: RVConfig): Unit = {
    when(now.privilege.mode === PrivilegeLevel.Machine.asUInt) {
      val mstatusOld = WireInit(now.privilege.csr.mstatus.asTypeOf(new MstatusStruct))
      val mstatusNew = WireInit(now.privilege.csr.mstatus.asTypeOf(new MstatusStruct))
      mstatusNew.mie      := mstatusOld.mpie
      next.privilege.mode := mstatusOld.mpp
      when(mstatusOld.mpp =/= PrivilegeLevel.Machine.asUInt) { mstatusNew.mprv := 0.U }
      mstatusNew.mpie := true.B
      // printf("MRET Mstatus: %x, Mode: %x\n", mstatusOld.asUInt, privilegeMode)
      if (config.csr.MisaExtList.contains('U')) {
        mstatusNew.mpp := PrivilegeLevel.User.asUInt
      } else {
        mstatusNew.mpp := PrivilegeLevel.Machine.asUInt
      }
      next.privilege.csr.mstatus := mstatusNew.asUInt
      retTarget                  := next.privilege.csr.mepc(VAddrBits - 1, 0)
      // printf("nextpc1:%x\n",now.privilege.csr.mepc)
      setPC(
        Mux(
          now.privilege.csr.IALIGN === 32.U,
          now.privilege.csr.mepc & ~3.U(XLEN.W),
          now.privilege.csr.mepc & ~1.U(XLEN.W)
        )
      )
      // printf("nextpc2:%x\n",next.pc)
    }.otherwise {
      raiseException(MExceptionCode.illegalInstruction)
    }
  }
  def Sret(): Unit = {
    val mstatusOld = WireInit(now.privilege.csr.mstatus.asTypeOf(new MstatusStruct))
    val mstatusNew = WireInit(now.privilege.csr.mstatus.asTypeOf(new MstatusStruct))
    // 3.1.6.5 Virtualization Support in mstatus Register
    // The TSR (Trap SRET) bit is a WARL field that supports intercepting the supervisor exception
    // return instruction, SRET. When TSR=1, attempts to execute SRET while executing in S-mode
    // will raise an illegal instruction exception. When TSR=0, this operation is permitted in S-mode.
    // TSR is read-only 0 when S-mode is not supported.
    val illegalSret      = now.privilege.mode < PrivilegeLevel.Supervisor.asUInt
    val illegalSModeSret = now.privilege.mode === PrivilegeLevel.Supervisor.asUInt && mstatusOld.tsr.asBool
    when(illegalSret || illegalSModeSret) {
      raiseException(MExceptionCode.illegalInstruction)
    }.otherwise {
      // FIXME: is mstatus not sstatus ?
      mstatusNew.sie             := mstatusOld.spie
      next.privilege.mode        := Cat(0.U(1.W), mstatusOld.spp)
      mstatusNew.spie            := true.B
      mstatusNew.spp             := PrivilegeLevel.User.asUInt
      mstatusNew.mprv            := 0x0.U // Volume II P21 " If xPP != M, xRET also sets MPRV = 0 "
      next.privilege.csr.mstatus := mstatusNew.asUInt
      retTarget                  := next.privilege.csr.sepc(VAddrBits - 1, 0)
      // printf("nextpc1:%x\n",now.privilege.csr.sepc)
      setPC(
        Mux(
          now.privilege.csr.IALIGN === 32.U,
          now.privilege.csr.sepc & ~3.U(XLEN.W),
          now.privilege.csr.sepc & ~1.U(XLEN.W)
        )
      )
      // printf("nextpc2:%x\n",next.pc)
      // printf("next mstatus:%x\n", next.privilege.csr.mstatus)
    }
  }
}
