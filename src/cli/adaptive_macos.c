// SPDX-License-Identifier: GPL-3.0
// Copyright (C) 2026 OKcontract Pte. Ltd.

#include <mach/mach.h>
#include <stdint.h>
#include <sys/sysctl.h>

// Free pages alone exclude the inactive file cache. Report pressure separately
// so the scheduler backs off even when inactive pages look plentiful.
int oksolc_available_memory(uint64_t *available) {
    int pressure = 0;
    size_t size = sizeof(pressure);
    if (sysctlbyname("kern.memorystatus_vm_pressure_level", &pressure, &size, NULL, 0) == 0 &&
        pressure > 1) {
        *available = 0;
        return 0;
    }

    mach_port_t host = mach_host_self();
    vm_statistics64_data_t stats;
    mach_msg_type_number_t count = HOST_VM_INFO64_COUNT;
    kern_return_t result = host_statistics64(host, HOST_VM_INFO64, (host_info64_t)&stats, &count);
    mach_port_deallocate(mach_task_self(), host);
    if (result != KERN_SUCCESS)
        return -1;
    *available = ((uint64_t)stats.free_count + stats.inactive_count) * vm_page_size;
    return 0;
}
