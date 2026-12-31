#ifndef PRISM_DURABLE_SYNC_H
#define PRISM_DURABLE_SYNC_H

#include <fcntl.h>
#include <unistd.h>

/* On macOS fsync alone can leave writes in the device's volatile cache.
 * Report a failed barrier to the caller, including on unsupported volumes. */
static inline int prism_durable_sync(int fd) {
#ifdef __APPLE__
    return fcntl(fd, F_FULLFSYNC);
#else
    return fsync(fd);
#endif
}

#endif
